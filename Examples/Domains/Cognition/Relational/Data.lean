module

public import RePPL.Ch.Syntax.Shape

/-! # Relational data

This file defines typed entity tuples and binary observations. `Source.lean` builds the
relational model over them, and `Examples/Papers/IRM2006/Model.lean` supplies the paper model
and inputs. -/

@[expose] public section

set_option autoImplicit false

namespace Examples.Domains.Cognition.Relational.Data

structure Signature (sizes : List Nat) where
  arity : Nat
  sorts : Fin arity → Fin sizes.length

def Signature.Tuple {sizes : List Nat} (signature : Signature sizes) :=
  (axis : Fin signature.arity) → Fin (sizes[signature.sorts axis])

structure Observation {sizes : List Nat} (signature : Signature sizes) where
  tuple : signature.Tuple
  value : Bool

def Signature.offset {sizes : List Nat} (signature : Signature sizes) (axis : Fin signature.arity) :
    Nat :=
  (sizes.take (signature.sorts axis).val).sum

def Signature.flatten {sizes : List Nat} (signature : Signature sizes) (tuple : signature.Tuple)
    (axis : Fin signature.arity) : Nat :=
  signature.offset axis + (tuple axis).val

def Signature.sameEntity {sizes : List Nat} (signature : Signature sizes) (tuple : signature.Tuple)
    (left right : Fin signature.arity) : Bool :=
  signature.sorts left == signature.sorts right && (tuple left).val == (tuple right).val

def Signature.hasSelfLink {sizes : List Nat} (signature : Signature sizes)
    (tuple : signature.Tuple) : Bool :=
  (List.finRange signature.arity).any fun left =>
    (List.finRange signature.arity).any fun right =>
      left != right && signature.sameEntity tuple left right

end Examples.Domains.Cognition.Relational.Data
