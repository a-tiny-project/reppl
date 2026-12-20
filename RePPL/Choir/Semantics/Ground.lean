module

public import RePPL.Ch.Syntax.Type.Fold
meta import RePPL.Ch.Syntax.Type.FoldStep

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Ground

open RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

def groundAlgebra : TyFold.Algebra (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) where
  unit := true
  bool := true
  atom := true
  nat := true
  real := fun _ => true
  index := fun _ => true
  product := fun _ _ left right => left && right
  sum := fun _ _ left right => left && right
  arrow := fun _ _ _ _ => false
  tensor := fun _ _ element => element
  thunk := fun _ _ _ => false
  data := fun _ _ _ fields => fields
  fieldsNil := true
  fieldsCons := fun _ _ head tail => head && tail
  listNil := true
  listCons := fun _ _ field tail => field && tail

noncomputable def _root_.RePPL.Choir.Semantics.Ground (ty : Ty) : Bool :=
  TyFold.walk groundAlgebra ty

noncomputable def GroundFields {children : Children} (fields : Fields children) : Bool :=
  TyFold.walkFields groundAlgebra fields

noncomputable def GroundFieldList {ctors : List (List Nat)} (fields : FieldList ctors) : Bool :=
  TyFold.walkList groundAlgebra fields

run_meta FoldStep.addTyFoldUnfolding ``Ground ``GroundFields ``GroundFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

end RePPL.Choir.Semantics.Ground
