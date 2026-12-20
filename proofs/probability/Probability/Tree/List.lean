module

public import Probability.Tree

set_option autoImplicit false

/-!
# Lists as trees

Lists form a signature with one sort and two constructors: the empty list, with
no child, and a cons, with one child. Over any field family, a native list of
cons fields is a list tree once a field is chosen for the empty list. Decoding
then encoding is the identity when that field is unique.
-/

namespace Probability.Signature

public section

universe v

namespace List

/-- The empty list and a cons, both of the one sort. -/
inductive Ctor : Unit → Type where
  | nil : Ctor ()
  | cons : Ctor ()

@[expose] def Ctor.arity : {sort : Unit} → Ctor sort → Nat
  | _, .nil => 0
  | _, .cons => 1

end List

/-- Lists: one sort, the empty list with no child and a cons with one. -/
abbrev list : Signature Unit where
  Ctor := List.Ctor
  arity := fun _ ctor => ctor.arity
  childSort := fun _ _ _ => ()

/-- The empty list is coded by zero and a cons by one. -/
def listCode : list.FibreCode where
  code := fun _ ctor => ctor.arity
  code_injective := by
    intro sort left right _
    cases left <;> cases right <;> first | rfl | contradiction

variable {Field : (sort : Unit) → list.Ctor sort → Type v}

/-- A native list as a list tree: the empty list carries `empty`, and each cons
carries its entry. -/
@[expose] def listEncode (empty : Field () .nil) : _root_.List (Field () .cons) → Tree list Field ()
  | [] => .node .nil empty (fun index => index.elim0)
  | head :: tail => .node .cons head (fun _ => listEncode empty tail)

/-- A list tree as a native list of its cons fields. -/
@[expose] def listDecode : {sort : Unit} → Tree list Field sort → _root_.List (Field () .cons)
  | _, .node .nil _ _ => []
  | _, .node .cons head children => head :: listDecode (children ⟨0, Nat.one_pos⟩)

theorem listDecode_listEncode (empty : Field () .nil) (values : _root_.List (Field () .cons)) :
    listDecode (listEncode empty values) = values := by
  induction values with
  | nil => rfl
  | cons head tail induction =>
    show head :: listDecode (listEncode empty tail) = head :: tail
    rw [induction]

theorem listEncode_listDecode [Subsingleton (Field () .nil)] (empty : Field () .nil)
    {sort : Unit} (tree : Tree list Field sort) : listEncode empty (listDecode tree) = tree := by
  induction tree with
  | node ctor field children induction =>
    cases ctor with
    | nil =>
      show Tree.node (signature := list) List.Ctor.nil empty (fun index => index.elim0) =
        Tree.node (signature := list) List.Ctor.nil field children
      rw [Subsingleton.elim empty field]
      exact congrArg (Tree.node (signature := list) List.Ctor.nil field)
        (funext fun (index : Fin 0) => index.elim0)
    | cons =>
      show Tree.node (signature := list) List.Ctor.cons field
          (fun _ => listEncode empty (listDecode (children ⟨0, Nat.one_pos⟩))) =
        Tree.node (signature := list) List.Ctor.cons field children
      rw [induction ⟨0, Nat.one_pos⟩]
      exact congrArg (Tree.node (signature := list) List.Ctor.cons field) (funext fun (index : Fin 1) => by
        have only : (⟨0, Nat.one_pos⟩ : Fin 1) = index :=
          Fin.ext (by have bound : index.val < 1 := index.isLt; show 0 = index.val; omega)
        subst only
        rfl)

end

end Probability.Signature
