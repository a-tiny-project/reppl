module

public import RePPL.Choir.Dialect.Value
public import RePPL.Ch.Exact.Table
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Syntax.Type.Fold

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Decode

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

def decodeAlgebra :
    TyFold.Algebra (fun ty => Dialect.Value ty → Option (ty.denote Exact.Core.base))
      (fun fields =>
        (sort ctor : Nat) →
          Dialect.Value.FieldsValue fields sort ctor →
          Option (fields.fieldDenote Exact.Core.base sort ctor))
      (fun fields =>
        (ctor : Nat) →
          Dialect.Value.FieldListValue fields ctor →
          Option (fields.fieldDenote Exact.Core.base ctor)) where
  unit := some
  bool := some
  atom := some
  nat := some
  real := fun _ => some
  index := fun _ => some
  product := fun _ _ left right value =>
    (left value.1).bind fun first => (right value.2).map fun second => (first, second)
  sum := fun _ _ left right value =>
    match value with
    | .inl value => (left value).map Sum.inl
    | .inr value => (right value).map Sum.inr
  arrow := fun _ _ _ _ _ => none
  tensor := fun shape _ element value =>
    Shape.product (fun result => some result) Option.bind shape fun index => element (value index)
  thunk := fun _ _ _ value => value.elim
  data := fun children _ _ fields =>
    Probability.Tree.traverseOption
      (fun sort (ctor : (Children.signature children).Ctor sort) field =>
        fields sort ctor.val field)
  fieldsNil := fun _ _ _ => some ()
  fieldsCons := fun _ _ head tail sort =>
    match sort with
    | 0 => head
    | sort + 1 => tail sort
  listNil := fun _ _ => some ()
  listCons := fun _ _ field tail ctor =>
    match ctor with
    | 0 => field
    | ctor + 1 => tail ctor

def decode (ty : Ty) : Dialect.Value ty → Option (ty.denote Exact.Core.base) :=
  TyFold.walk decodeAlgebra ty

def decodeFields {children : Children} (fields : Fields children) :
    (sort ctor : Nat) →
      Dialect.Value.FieldsValue fields sort ctor →
      Option (fields.fieldDenote Exact.Core.base sort ctor) :=
  TyFold.walkFields decodeAlgebra fields

def decodeFieldList {ctors : List (List Nat)} (fields : FieldList ctors) :
    (ctor : Nat) →
      Dialect.Value.FieldListValue fields ctor →
      Option (fields.fieldDenote Exact.Core.base ctor) :=
  TyFold.walkList decodeAlgebra fields

def decodedTable (result : Ty) (table : Exact.Table (Dialect.Value result)) :
    Exact.Table (result.denote Exact.Core.base) :=
  table.bind fun stored => (decode result stored).elim 0 Exact.Table.dirac

run_meta FoldStep.addTyFoldUnfolding ``decode ``decodeFields ``decodeFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

end RePPL.Choir.Semantics.Decode
