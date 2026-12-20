module
public import RePPL.Ch.Syntax.Shape

public import RePPL.Choir.Semantics.Symbolic.Value
public import RePPL.Choir.Dialect.Value
public import RePPL.Ch.Syntax.Type.Fold

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Convert

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

def leaf? {α : Type} : Draw.Decision α → Option α
  | .leaf value => some value
  | .branch _ _ _ => none

structure Codec (ty : Ty) where
  embed : Dialect.Value ty → Option (Value ty)
  reify : Value ty → Option (Dialect.Value ty)

structure FieldsCodec {children : Children} (fields : Fields children) where
  embed : (sort ctor : Nat) → Dialect.Value.FieldsValue fields sort ctor → Option (Value.FieldsValue fields sort ctor)
  reify : (sort ctor : Nat) → Value.FieldsValue fields sort ctor → Option (Dialect.Value.FieldsValue fields sort ctor)

structure FieldListCodec {ctors : List (List Nat)} (fields : FieldList ctors) where
  embed : (ctor : Nat) → Dialect.Value.FieldListValue fields ctor → Option (Value.FieldListValue fields ctor)
  reify : (ctor : Nat) → Value.FieldListValue fields ctor → Option (Dialect.Value.FieldListValue fields ctor)

def codecAlgebra : TyFold.Lazy.Algebra Codec FieldsCodec FieldListCodec where
  unit := ⟨some, some⟩
  bool := ⟨some, some⟩
  atom := ⟨some, some⟩
  nat := ⟨some, some⟩
  real := fun domain =>
    ⟨fun value => some (.inl value), fun value =>
      match value with
      | .inl concrete => some concrete
      | .inr symbolic =>
          symbolic.constant?.bind fun term =>
            match Exact.Core.classify domain term with
            | .inl _ => none
            | .inr refined => some refined⟩
  index := fun _ => ⟨some, some⟩
  product := fun _ _ left right =>
    ⟨fun value => do return (← (left ()).embed value.1, ← (right ()).embed value.2),
      fun value => do return (← (left ()).reify value.1, ← (right ()).reify value.2)⟩
  sum := fun _ _ left right =>
    ⟨fun value =>
        match value with
        | .inl value => ((left ()).embed value).map Sum.inl
        | .inr value => ((right ()).embed value).map Sum.inr, fun value =>
          match value with
          | .inl value => ((left ()).reify value).map Sum.inl
          | .inr value => ((right ()).reify value).map Sum.inr⟩
  arrow := fun _ _ argument result =>
    ⟨fun function => some fun value => do
        let concrete ← (argument ()).reify value
        let answer ← function concrete
        return .leaf (← (result ()).embed answer), fun function => some fun value => do
          let symbolic ← (argument ()).embed value
          let tree ← function symbolic
          let answer ← leaf? tree
          (result ()).reify answer⟩
  tensor := fun shape _ element =>
    ⟨fun value =>
        Shape.product some Option.bind shape fun index => (element ()).embed (value index),
      fun value =>
        Shape.product some Option.bind shape fun index => (element ()).reify (value index)⟩
  thunk := fun _ _ _ => ⟨fun value => value.elim, fun value => value.elim⟩
  data := fun children _ _ fields =>
    ⟨Probability.Tree.traverseOption (fun sort (ctor : (Children.signature children).Ctor sort) =>
        (fields ()).embed sort ctor.val),
      Probability.Tree.traverseOption (fun sort (ctor : (Children.signature children).Ctor sort) =>
        (fields ()).reify sort ctor.val)⟩
  fieldsNil := ⟨fun _ _ _ => some (), fun _ _ _ => some ()⟩
  fieldsCons := fun _ _ head tail =>
    ⟨fun sort =>
        match sort with
        | 0 => (head ()).embed
        | sort + 1 => (tail ()).embed sort, fun sort =>
          match sort with
          | 0 => (head ()).reify
          | sort + 1 => (tail ()).reify sort⟩
  listNil := ⟨fun _ _ => some (), fun _ _ => some ()⟩
  listCons := fun _ _ field tail =>
    ⟨fun ctor =>
        match ctor with
        | 0 => (field ()).embed
        | ctor + 1 => (tail ()).embed ctor, fun ctor =>
          match ctor with
          | 0 => (field ()).reify
          | ctor + 1 => (tail ()).reify ctor⟩

def embed (ty : Ty) : Dialect.Value ty → Option (Value ty) :=
  (TyFold.Lazy.walk codecAlgebra ty).embed

def reify (ty : Ty) : Value ty → Option (Dialect.Value ty) :=
  (TyFold.Lazy.walk codecAlgebra ty).reify

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Entry.embed (entry : Dialect.Value.Entry) :
    Option Value.Entry :=
  (Convert.embed entry.ty entry.value).map fun value => ⟨entry.ty, value⟩

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Entry.reify (entry : Value.Entry) :
    Option Dialect.Value.Entry :=
  (Convert.reify entry.ty entry.value).map fun value => ⟨entry.ty, value⟩

def _root_.RePPL.Choir.Semantics.Symbolic.Value.Store.reify (store : Value.Store) :
    Dialect.Value.Store :=
  fun level => (store level).bind Value.Entry.reify

end RePPL.Choir.Semantics.Symbolic.Convert
