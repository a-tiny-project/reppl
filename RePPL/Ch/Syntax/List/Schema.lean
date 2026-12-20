module

public import RePPL.Ch.Syntax.List.Declaration
public import Probability.Tree.Law
public import Probability.Tree.ListLaw

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.List.Schema

open Probability

abbrev signature := Type.Children.signature Declaration.children

@[reducible] def Field (α : Type) (sort : Nat) (ctor : signature.Ctor sort) : Type :=
  match sort with
  | 0 =>
      match ctor.val with
      | 0 => Unit
      | ctor + 1 =>
          match ctor with
          | 0 => α
          | _ + 1 => Unit
  | _ + 1 => Unit

abbrev Carrier (α : Type) := Tree signature (Field α) 0

def nil {α : Type} : Carrier α := .node ⟨0, by decide⟩ () (fun index => index.elim0)

def cons {α : Type} (head : α) (tail : Carrier α) : Carrier α :=
  .node ⟨1, by decide⟩ head (fun index => by
    cases index with
    | mk index bound =>
        cases index with
        | zero => exact tail
        | succ index =>
            change index + 1 < 1 at bound
            omega)

def encode {α : Type} : List α → Carrier α
  | [] => nil
  | head :: tail => cons head (encode tail)

def Result (α : Type) : Nat → Type
  | 0 => List α
  | _ + 1 => Empty

def decodeAlgebra (α : Type) :
    (sort : Nat) → Tree.Layer signature (Field α) (Result α) sort → Result α sort
  | 0, ⟨⟨0, _⟩, _, _⟩ => []
  | 0, ⟨⟨1, _⟩, head, tail⟩ => head :: tail ⟨0, Nat.zero_lt_succ 0⟩
  | 0, ⟨⟨_ + 2, bound⟩, _, _⟩ =>
      False.elim (by
        change _ + 2 < 2 at bound
        omega)
  | _ + 1, ⟨ctor, _, _⟩ => ctor.elim0

def decode {α : Type} (tree : Carrier α) : List α := Tree.fold (decodeAlgebra α) tree

def encodeAt (α : Type) : (sort : Nat) → Result α sort → Tree signature (Field α) sort
  | 0, values => encode values
  | _ + 1, impossible => nomatch impossible

theorem decode_encode {α : Type} (values : List α) : decode (encode values) = values := by
  induction values with
  | nil => rfl
  | cons head tail induction =>
      change head :: decode (encode tail) = head :: tail
      exact congrArg (List.cons head) induction

theorem encode_algebra {α : Type} (sort : Nat)
    (layer : Tree.Layer signature (Field α) (Result α) sort) :
    encodeAt α sort (decodeAlgebra α sort layer) = Tree.roll (layer.map (encodeAt α)) := by
  cases sort with
  | succ sort => exact layer.1.elim0
  | zero =>
      rcases layer with ⟨⟨ctor, bound⟩, field, tail⟩
      cases ctor with
      | zero =>
          cases field
          apply congrArg (Tree.node (signature := signature) (Field := Field α) ⟨0, bound⟩ ())
          funext index
          exact index.elim0
      | succ ctor =>
          cases ctor with
          | zero =>
              apply congrArg
                (Tree.node (signature := signature) (Field := Field α) ⟨1, bound⟩ field)
              funext index
              have only : index = (⟨0, by decide⟩ : Fin 1) := Fin.ext (by
                change index.val = 0
                have bound := index.isLt
                change index.val < 1 at bound
                omega)
              cases only
              rfl
          | succ ctor =>
              change ctor + 2 < 2 at bound
              omega

theorem encode_decode {α : Type} (tree : Carrier α) : encode (decode tree) = tree :=
  (Tree.fold_fusion (decodeAlgebra α) (fun _ layer => Tree.roll layer) (encodeAt α) encode_algebra
      tree).trans
    (Tree.fold_identity tree)

def foldAlgebra {α β : Type} (step : α → β → β) (initial : β) :
    (sort : Nat) → Tree.Layer signature (Field α) (fun _ => β) sort → β
  | 0, ⟨⟨0, _⟩, _, _⟩ => initial
  | 0, ⟨⟨1, _⟩, head, tail⟩ => step head (tail ⟨0, Nat.zero_lt_succ 0⟩)
  | 0, ⟨⟨_ + 2, bound⟩, _, _⟩ =>
      False.elim (by
        change _ + 2 < 2 at bound
        omega)
  | _ + 1, ⟨ctor, _, _⟩ => ctor.elim0

def fold {α β : Type} (step : α → β → β) (initial : β) (tree : Carrier α) : β :=
  Tree.fold (foldAlgebra step initial) tree

theorem fold_encode {α β : Type} (step : α → β → β) (initial : β) (values : List α) :
    fold step initial (encode values) = values.foldr step initial := by
  induction values with
  | nil => rfl
  | cons head tail induction =>
      change step head (fold step initial (encode tail)) = step head (tail.foldr step initial)
      exact congrArg (step head) induction

theorem fold_decode {α β : Type} (step : α → β → β) (initial : β) (tree : Carrier α) :
    fold step initial tree = (decode tree).foldr step initial :=
  (congrArg (fold step initial) (encode_decode tree)).symm.trans
    (fold_encode step initial (decode tree))

theorem castTree_node
    {first second : (sort : Nat) → signature.Ctor sort → Type}
    (same : first = second) {sort : Nat} (ctor : signature.Ctor sort)
    (field : first sort ctor)
    (children : (index : Fin (signature.arity sort ctor)) →
      Tree signature first (signature.childSort sort ctor index)) :
    cast (congrArg (fun family => Tree signature family sort) same)
        (Tree.node ctor field children) =
      Tree.node ctor (cast (congrArg (fun family => family sort ctor) same) field) (fun index =>
        cast
          (congrArg
            (fun family => Tree signature family (signature.childSort sort ctor index))
            same)
          (children index)) := by
  cases same
  rfl

end RePPL.Ch.Syntax.List.Schema
