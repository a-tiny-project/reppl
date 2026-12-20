module

public import RePPL.Ch.Syntax.List.Schema

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.List.Map

open Probability

def fieldMap {α β : Type} (function : α → β) :
    (sort : Nat) →
      (ctor : Schema.signature.Ctor sort) →
      Schema.Field α sort ctor →
      Schema.Field β sort ctor
  | 0, ⟨0, _⟩, _ => ()
  | 0, ⟨1, _⟩, head => function head
  | 0, ⟨_ + 2, bound⟩, _ =>
      False.elim (by
        change _ + 2 < 2 at bound
        omega)
  | _ + 1, ctor, _ => ctor.elim0

def map {α β : Type} (function : α → β) (tree : Schema.Carrier α) : Schema.Carrier β :=
  Tree.mapFields (fieldMap function) tree

theorem map_nil {α β : Type} (function : α → β) : map function Schema.nil = Schema.nil := by
  dsimp only [map, Schema.nil, Tree.mapFields, fieldMap]
  apply congrArg (Tree.node (signature := Schema.signature) (Field := Schema.Field β) (sort := 0)
    ⟨0, by decide⟩ ())
  funext index
  exact index.elim0

theorem map_cons {α β : Type} (function : α → β) (head : α) (tail : Schema.Carrier α) :
    map function (Schema.cons head tail) = Schema.cons (function head) (map function tail) := by
  dsimp only [map, Schema.cons, Tree.mapFields, fieldMap]
  apply congrArg (Tree.node (signature := Schema.signature) (Field := Schema.Field β) (sort := 0)
    ⟨1, by decide⟩ (function head))
  funext index
  cases index with
  | mk index bound =>
      cases index with
      | zero => rfl
      | succ index =>
          change index + 1 < 1 at bound
          omega

theorem map_encode {α β : Type} (function : α → β) (values : List α) :
    map function (Schema.encode values) = Schema.encode (values.map function) := by
  induction values with
  | nil => exact map_nil function
  | cons head tail induction =>
      change map function (Schema.cons head (Schema.encode tail)) = Schema.cons (function head) (Schema.encode (tail.map function))
      rw [map_cons, induction]

theorem decode_map {α β : Type} (function : α → β) (tree : Schema.Carrier α) :
    Schema.decode (map function tree) = (Schema.decode tree).map function := by
  rw [← Schema.encode_decode tree, map_encode, Schema.decode_encode, Schema.decode_encode]

theorem map_map {α β γ : Type} (first : α → β) (second : β → γ) (tree : Schema.Carrier α) :
    map second (map first tree) = map (fun value => second (first value)) tree := by
  rw [← Schema.encode_decode tree, map_encode, map_encode, map_encode, List.map_map]
  rfl

end RePPL.Ch.Syntax.List.Map
