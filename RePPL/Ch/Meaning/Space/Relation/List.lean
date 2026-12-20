module

public import RePPL.Ch.Meaning.Space.Relation
public import RePPL.Ch.Meaning.FirstOrder.List
public import RePPL.Ch.Surface.Derived.ListLaw
public import Probability.Relation.List
meta import Trust.Claim

@[expose] public section

/-!
# The raw relation at lists

A quasi-Borel list related to a raw list decodes to a list related to the
raw list's decoding, element by element (`related_list`): they have one
length, and corresponding elements are related. The element type is any
type, so a list of functions is covered.

`Related` at a list is the tree lift of the list declaration's field
relations. `lift_decode` reads a lifted pair of list trees as lifted lists,
and `cast_lift` carries a lift along equal field families, which is how the
declaration's fields meet the list schema's.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Relation

open Probability

/-- A relation of elements, as a relation of the list schema's fields: the
relation at a cell's head, and nothing elsewhere. -/
def fieldLift {α β : Type} (relation : α → β → Prop) :
    (sort : Nat) → (ctor : Syntax.List.Schema.signature.Ctor sort) →
      Syntax.List.Schema.Field α sort ctor → Syntax.List.Schema.Field β sort ctor → Prop
  | 0, ⟨0, _⟩, _, _ => True
  | 0, ⟨1, _⟩, head, other => relation head other
  | 0, ⟨_ + 2, _⟩, _, _ => True
  | _ + 1, _, _, _ => True

/-- Lifted results of the list schema's decoding: lifted lists at the list
sort. -/
def ResultLift {α β : Type} (relation : α → β → Prop) :
    (sort : Nat) → Syntax.List.Schema.Result α sort → Syntax.List.Schema.Result β sort → Prop
  | 0, values, others => Relation.ListLift relation values others
  | _ + 1, _, _ => True

/-- Lifted list trees fold to lifted results. -/
theorem lift_fold {α β : Type} {relation : α → β → Prop} {sort : Nat}
    {tree : Tree Syntax.List.Schema.signature (Syntax.List.Schema.Field α) sort}
    {other : Tree Syntax.List.Schema.signature (Syntax.List.Schema.Field β) sort}
    (lifted : Tree.Lift (fieldLift relation) tree other) :
    ResultLift relation sort (Tree.fold (Syntax.List.Schema.decodeAlgebra α) tree)
      (Tree.fold (Syntax.List.Schema.decodeAlgebra β) other) := by
  induction lifted with
  | @node sort ctor field image children images related _ induction =>
      cases sort with
      | succ sort => exact ctor.elim0
      | zero =>
          cases ctor with
          | mk ctor bound =>
              cases ctor with
              | zero => exact Relation.ListLift.nil
              | succ ctor =>
                  cases ctor with
                  | zero => exact Relation.ListLift.cons related (induction ⟨0, Nat.zero_lt_succ 0⟩)
                  | succ ctor =>
                      exact False.elim (by
                        change ctor + 2 < 2 at bound
                        omega)

/-- Lifted list trees decode to lifted lists. -/
theorem lift_decode {α β : Type} {relation : α → β → Prop}
    {tree : Syntax.List.Schema.Carrier α} {other : Syntax.List.Schema.Carrier β}
    (lifted : Tree.Lift (fieldLift relation) tree other) :
    Relation.ListLift relation (Syntax.List.Schema.decode tree)
      (Syntax.List.Schema.decode other) :=
  lift_fold lifted

/-- A lift implies the lift of every relation its field relation implies. -/
theorem lift_mono {Field Image : (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → Type}
    {relation other : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop}
    (implies : ∀ sort ctor field image, relation sort ctor field image →
      other sort ctor field image)
    {sort : Nat} {tree : Tree Syntax.List.Schema.signature Field sort}
    {image : Tree Syntax.List.Schema.signature Image sort}
    (lifted : Tree.Lift relation tree image) : Tree.Lift other tree image := by
  induction lifted with
  | node ctor related _ induction => exact .node ctor (implies _ _ _ _ related) induction

/-- A lift carried along equal field families is a lift of every relation the
field relation implies across the families. -/
theorem cast_lift
    {first second images final : (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → Type}
    (sourceEqual : first = second) (targetEqual : images = final)
    (relation : ∀ sort ctor, first sort ctor → images sort ctor → Prop)
    (other : ∀ sort ctor, second sort ctor → final sort ctor → Prop)
    (implies : ∀ sort ctor field image, relation sort ctor field image →
      other sort ctor (cast (congrArg (fun family => family sort ctor) sourceEqual) field)
        (cast (congrArg (fun family => family sort ctor) targetEqual) image))
    {tree : Tree Syntax.List.Schema.signature first 0}
    {image : Tree Syntax.List.Schema.signature images 0}
    (lifted : Tree.Lift relation tree image) :
    Tree.Lift other
      (cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0) sourceEqual) tree)
      (cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0) targetEqual)
        image) := by
  cases sourceEqual
  cases targetEqual
  exact lift_mono implies lifted

/-- A quasi-Borel list related to a raw list decodes to a list related to the
raw list's decoding, element by element. -/
@[trust_claim] theorem related_list {element : Syntax.Type.Ty}
    (semantic : (Types.space (.list element)).Carrier)
    (raw : (Syntax.Type.Ty.list element).denote Carrier.Base.base)
    (related : Related (.list element) semantic raw) :
    Relation.ListLift (Related element) (FirstOrder.List.decode semantic)
      (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element raw) := by
  have sourceEqual : (fun sort ctor =>
        (Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
          ctor.val).Carrier) =
      Syntax.List.Schema.Field (Types.space element).Carrier := by
    funext sort ctor
    cases sort with
    | succ sort => rfl
    | zero =>
        cases ctor with
        | mk ctor bound =>
            cases ctor with
            | zero => rfl
            | succ ctor => cases ctor <;> rfl
  have targetEqual : (fun sort ctor =>
        (Syntax.List.Declaration.fields element).fieldDenote Carrier.Base.base sort ctor.val) =
      Syntax.List.Schema.Field (element.denote Carrier.Base.base) := by
    funext sort ctor
    cases sort with
    | succ sort => rfl
    | zero =>
        cases ctor with
        | mk ctor bound =>
            cases ctor with
            | zero => rfl
            | succ ctor => cases ctor <;> rfl
  rw [Surface.Derived.ListLaw.denoteDecode_eq_cast]
  refine lift_decode (relation := Related element) ?_
  refine cast_lift sourceEqual targetEqual
    (fun sort (ctor : Syntax.List.Schema.signature.Ctor sort) =>
      Fields.fieldRelated (Syntax.List.Declaration.fields element) sort ctor.val)
    (fieldLift (Related element)) ?_ related
  intro sort ctor field image fieldRelated
  cases sort with
  | succ sort => exact ctor.elim0
  | zero =>
      cases ctor with
      | mk ctor bound =>
          cases ctor with
          | zero => trivial
          | succ ctor =>
              cases ctor with
              | zero => exact fieldRelated
              | succ ctor => trivial

end RePPL.Ch.Meaning.Space.Relation
