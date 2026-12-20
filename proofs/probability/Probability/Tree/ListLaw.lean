module

public import Probability.Relation.List
public import Probability.Tree.List
public import Probability.Tree.Law

set_option autoImplicit false

namespace Probability.Signature

public section

universe v w x

open Tree

variable {Field : (sort : Unit) → list.Ctor sort → Type v} {Image : (sort : Unit) → list.Ctor sort → Type w}

theorem listLift_listDecode {relation : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop} {sort : Unit}
    {tree : Tree list Field sort} {other : Tree list Image sort} (lifted : Lift relation tree other) :
    Relation.ListLift (relation () .cons) (listDecode tree) (listDecode other) := by
  induction lifted with
  | node ctor related _ induction =>
      cases ctor with
      | nil => exact .nil
      | cons => exact .cons related (induction ⟨0, Nat.one_pos⟩)

theorem lift_listEncode_iff {relation : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop}
    (empty : Field () .nil) (emptyImage : Image () .nil) (values : List (Field () .cons))
    (images : List (Image () .cons)) :
    Lift relation (listEncode empty values) (listEncode emptyImage images) ↔
      relation () .nil empty emptyImage ∧ Relation.ListLift (relation () .cons) values images := by
  constructor
  · intro lifted
    refine ⟨?_, ?_⟩
    · have atEnd : ∀ (values : List (Field () .cons)) (images : List (Image () .cons)),
          Lift relation (listEncode empty values) (listEncode emptyImage images) →
            relation () .nil empty emptyImage := by
        intro values
        induction values with
        | nil =>
            intro images lifted
            cases images with
            | nil => exact (Lift.node_iff.mp lifted).1
            | cons => cases lifted
        | cons _ _ induction =>
            intro images lifted
            cases images with
            | nil => cases lifted
            | cons _ tail => exact induction tail ((Lift.node_iff.mp lifted).2 ⟨0, Nat.one_pos⟩)
      exact atEnd values images lifted
    · simpa only [listDecode_listEncode] using listLift_listDecode lifted
  · rintro ⟨related, lists⟩
    induction lists with
    | nil => exact .node (signature := list) List.Ctor.nil related fun index => index.elim0
    | cons head _ induction => exact .node (signature := list) List.Ctor.cons head fun _ => induction

@[expose, reducible] def listFields (α : Type v) : (sort : Unit) → list.Ctor sort → Type v
  | _, .nil => PUnit
  | _, .cons => α

@[expose] def listRelation {α : Type v} {β : Type w} (related : α → β → Prop) :
    ∀ sort (ctor : list.Ctor sort), listFields α sort ctor → listFields β sort ctor → Prop
  | _, .nil, _, _ => True
  | _, .cons, value, image => related value image

end

end Probability.Signature
