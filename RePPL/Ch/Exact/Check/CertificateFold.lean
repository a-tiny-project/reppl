module

public import RePPL.Ch.Exact.Check.Certificate
public import Probability.Tree.Map

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Fields

open RePPL.Ch.Exact.Core RePPL.Ch.Exact.Check.Certificate

def _root_.RePPL.Ch.Syntax.Type.Fields.algebraCertAlgebra :
    Syntax.Type.Fold.TyFold.Algebra (fun _ => Unit)
      (fun fields =>
        (child result : Nat → Syntax.Type.Ty) →
          Cert (fields.algebraOver child result) →
          (sort : Nat) →
          (fields.layerOver child sort).denote base →
          Cert (fields.layerOver child sort) →
          Option (Cert (result sort)))
      (fun _ => Unit) where
  unit := ()
  bool := ()
  atom := ()
  nat := ()
  real := fun _ => ()
  index := fun _ => ()
  product := fun _ _ _ _ => ()
  sum := fun _ _ _ _ => ()
  arrow := fun _ _ _ _ => ()
  tensor := fun _ _ _ => ()
  thunk := fun _ _ _ => ()
  data := fun _ _ _ _ => ()
  fieldsNil := fun _ _ _ _ _ _ => none
  fieldsCons := fun head tail _ rest child result => by
    cases tail with
    | nil =>
        intro cert sort
        cases sort with
        | zero => exact fun layer layerCert => cert layer layerCert
        | succ sort => exact fun _ _ => none
    | cons next tail =>
        intro cert sort
        cases sort with
        | zero => exact fun layer layerCert => cert.1 layer layerCert
        | succ sort => exact rest child (fun sort => result (sort + 1)) cert.2 sort
  listNil := ()
  listCons := fun _ _ _ _ => ()

def _root_.RePPL.Ch.Syntax.Type.Fields.algebraCertAt (child : Nat → Syntax.Type.Ty)
    {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
    (result : Nat → Syntax.Type.Ty) :
    Cert (fields.algebraOver child result) →
      (sort : Nat) →
      (fields.layerOver child sort).denote base →
      Cert (fields.layerOver child sort) →
      Option (Cert (result sort)) :=
  Syntax.Type.Fold.TyFold.walkFields Syntax.Type.Fields.algebraCertAlgebra fields child result

end RePPL.Ch.Fields

namespace RePPL.Ch.Finite

namespace Cert

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.fold {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (results : List Syntax.Type.Ty)
    (algebra : (Syntax.Type.Ty.algebra fields results).denote Exact.Core.base)
    (algebraCert : Exact.Check.Certificate.Cert (Syntax.Type.Ty.algebra fields results))
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base) :
    Exact.Check.Certificate.Cert (.data children fields sort) →
      Option ((results.getD sort .unit).denote Exact.Core.base ×
        Exact.Check.Certificate.Cert (results.getD sort .unit)) :=
  Probability.Tree.fold
    (Result := fun sort =>
      Exact.Check.Certificate.Cert (.data children fields sort) →
        Option ((results.getD sort .unit).denote Exact.Core.base ×
          Exact.Check.Certificate.Cert (results.getD sort .unit)))
    (fun sort layer cert => do
      let children ← Probability.Fin.optionPi fun index =>
        layer.2.2 index (Exact.Check.Certificate.Cert.child cert index.val _)
      let value := fields.closeLayer Exact.Core.base (fun sort => results.getD sort .unit) sort
        ⟨layer.1, layer.2.1, fun index => (children index).1⟩
      let layerCert := fields.closeCert (fun sort => results.getD sort .unit) sort layer.1
        (cert [] sort layer.1.val, fun index => (children index).2)
      let resultCert ← fields.algebraCertAt (fun sort => results.getD sort .unit)
        (fun sort => results.getD sort .unit) algebraCert sort value layerCert
      return (fields.algebraAt Exact.Core.base (fun sort => results.getD sort .unit)
        (fun sort => results.getD sort .unit) algebra sort value, resultCert)) tree

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.fold_value {children : Syntax.Type.Children}
    (fields : Syntax.Type.Fields children) (results : List Syntax.Type.Ty)
    (algebra : (Syntax.Type.Ty.algebra fields results).denote Exact.Core.base)
    (algebraCert : Exact.Check.Certificate.Cert (Syntax.Type.Ty.algebra fields results))
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort))
    (folded : (results.getD sort .unit).denote Exact.Core.base ×
      Exact.Check.Certificate.Cert (results.getD sort .unit))
    (found : Exact.Check.Certificate.Cert.fold fields results algebra algebraCert tree cert =
      some folded) :
    folded.1 =
      Probability.Tree.fold
        (fun sort layer =>
          fields.algebraAt Exact.Core.base (fun sort => results.getD sort .unit)
            (fun sort => results.getD sort .unit) algebra sort
            (fields.closeLayer Exact.Core.base (fun sort => results.getD sort .unit) sort layer))
        tree := by
  induction tree with
  | node ctor field children induction =>
      simp only [Exact.Check.Certificate.Cert.fold, Probability.Tree.fold] at found
      obtain ⟨childrenResults, childrenFound, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨resultCert, _, found⟩ := Option.bind_eq_some_iff.mp found
      cases Option.some.inj found
      have childValues : (fun index => (childrenResults index).1) =
          (fun index =>
            Probability.Tree.fold
              (fun sort layer =>
                fields.algebraAt Exact.Core.base (fun sort => results.getD sort .unit)
                  (fun sort => results.getD sort .unit) algebra sort
                  (fields.closeLayer Exact.Core.base (fun sort => results.getD sort .unit) sort
                    layer))
              (children index)) := by
        funext index
        exact induction index (Exact.Check.Certificate.Cert.child cert index.val _)
          (childrenResults index) ((Probability.Fin.optionPi_eq_some _ _).mp childrenFound index)
      change fields.algebraAt Exact.Core.base (fun sort => results.getD sort .unit)
          (fun sort => results.getD sort .unit) algebra _
          (fields.closeLayer Exact.Core.base (fun sort => results.getD sort .unit) _
            ⟨ctor, field, fun index => (childrenResults index).1⟩) = _
      rw [childValues]
      rfl

end Cert

end RePPL.Ch.Finite
