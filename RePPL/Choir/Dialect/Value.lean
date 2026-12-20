module

import RePPL.Choir.Dialect
public import Probability.Tree.Map
public import RePPL.Ch.Exact.Core

@[expose] public section

/-! The dialect's value carrier, and the store an operation reads its operands
from. `RePPL/Choir/Semantics.lean` says what each operation does with them. -/

set_option autoImplicit false

namespace RePPL.Choir.Dialect.Value

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- What a value carrier leaves open: how a real is held, and the effect an
arrow's answer carries beyond partiality, with the two operations a fold needs
of it. The concrete evaluator holds terms and answers plainly; the symbolic one
holds affine forms and answers with a decision tree. -/
structure _root_.RePPL.Choir.Dialect.Carrier where
  real : Domain → Type
  effect : Type → Type
  pi : {count : Nat} → {values : Fin count → Type} →
    ((index : Fin count) → effect (values index)) → effect ((index : Fin count) → values index)
  bind : {α β : Type} → effect α → (α → Option (effect β)) → Option (effect β)

mutual
/-- A carrier's values. A stored function is partial because the region that
computes it may fail, and its answer carries the carrier's effect. -/
@[implicit_reducible] def _root_.RePPL.Choir.Dialect.Carrier.Value (carrier : Carrier) : Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .atom => String
  | .nat => Nat
  | .real d => carrier.real d
  | .index shape => Shape.Index shape
  | .product left right => Carrier.Value carrier left × Carrier.Value carrier right
  | .sum left right => Sum (Carrier.Value carrier left) (Carrier.Value carrier right)
  | .arrow argument result =>
      Carrier.Value carrier argument → Option (carrier.effect (Carrier.Value carrier result))
  | .tensor shape element => Shape.Index shape → Carrier.Value carrier element
  | .thunk _ _ => Empty
  | .data children fields sort =>
      Probability.Tree (Children.signature children)
        (fun sort ctor => Carrier.FieldsValue carrier fields sort ctor.val) sort
/-- A carrier's value of a constructor's field, by sort and constructor
position. A position past the end has `Unit`, which no tree reaches. -/
@[implicit_reducible] def _root_.RePPL.Choir.Dialect.Carrier.FieldsValue (carrier : Carrier) :
    {children : Children} → Fields children → Nat → Nat → Type
  | _, .nil, _ => fun _ => Unit
  | _, .cons head _, 0 => Carrier.FieldListValue carrier head
  | _, .cons _ tail, sort + 1 => Carrier.FieldsValue carrier tail sort
/-- A carrier's value of a constructor's field, by position. -/
@[implicit_reducible] def _root_.RePPL.Choir.Dialect.Carrier.FieldListValue (carrier : Carrier) :
    {ctors : List (List Nat)} → FieldList ctors → Nat → Type
  | _, .nil, _ => Unit
  | _, .cons field _, 0 => Carrier.Value carrier field
  | _, .cons _ rest, ctor + 1 => Carrier.FieldListValue carrier rest ctor
end

/-- The dialect's carrier: a real is a `Term`, and a nonnegative, positive or
unit-interval real is a term with that bound; an answer carries no effect. At
every type but an arrow it is the term evaluator's carrier,
`Ty.denote Finite.base`. `Related` relates the two. -/
abbrev _root_.RePPL.Choir.Dialect.carrier : Carrier where
  real d := (Ty.real d).denote Exact.Core.base
  effect α := α
  pi answers := answers
  bind value continuation := continuation value

/-- The dialect's value carrier. -/
abbrev _root_.RePPL.Choir.Dialect.Value : Ty → Type := carrier.Value

/-- The dialect carrier of a constructor's field, by sort and constructor
position. -/
abbrev FieldsValue {children : Children} (fields : Fields children) : Nat → Nat → Type :=
  carrier.FieldsValue fields

/-- The dialect carrier of a constructor's field, by position. -/
abbrev FieldListValue {ctors : List (List Nat)} (fields : FieldList ctors) : Nat → Type :=
  carrier.FieldListValue fields

/-- A stored value, with the type it was stored at. Operand types are not
recorded in the mirror -- `church.first` names the type it projects out and not
the type it discards -- so a store entry carries its own type and the evaluator
reads it back. -/
structure Entry where
  ty : Ty
  value : Value ty

/-- A store sends a de Bruijn level to the value defined there. -/
def Store : Type := Nat → Option Entry

namespace Store

/-- The store before any operation has run. -/
def empty : Store := fun _ => none

/-- Define a level. -/
def set (store : Store) (level : Nat) (entry : Entry) : Store :=
  fun probe => if probe = level then some entry else store probe

/-- Read a level at an expected type, or refuse. -/
def read (store : Store) (level : Nat) (ty : Ty) : Option (Value ty) :=
  match store level with
  | none => none
  | some entry => if same : entry.ty = ty then some (same ▸ entry.value) else none

end Store

/-- Read a store entry at an expected type. -/
def Entry.read (entry : Entry) (ty : Ty) : Option (Value ty) :=
  if same : entry.ty = ty then some (same ▸ entry.value) else none

end RePPL.Choir.Dialect.Value
