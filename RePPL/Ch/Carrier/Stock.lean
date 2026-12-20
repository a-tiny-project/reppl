module

public import RePPL.Ch.Carrier.Stock.Compound
public import Probability.Measure.Tree.Reference
meta import Trust.Claim

@[expose] public section

/-! A result type determines its stock measure. The selection covers first-order
data, including finite tensors, lists and declared trees. A tree's stock is the
reference over its shapes of its fields' stocks. Function and
suspended-computation types have no stock, even when their values have a
measurable carrier. -/

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Stock

open Probability.Measure
open Syntax Syntax.FirstOrder

/-- The selected carrier and its reference, including the s-finiteness witness. -/
structure Reference (ty : Type.Ty) where
  result : FirstOrder ty
  stock : Discrete.MeasureData result.space

/-- The selected carriers and references of a declaration's fields, by sort and
constructor position. -/
structure FieldsReference {children : Type.Children} (fields : Type.Fields children) where
  result : FirstOrderFields fields
  stock : ∀ sort ctor, Discrete.MeasureData (FirstOrder.fieldsSpace result sort ctor)

/-- The selected carriers and references of constructors' fields, by position. -/
structure FieldListReference {ctors : List (List Nat)} (fields : Type.FieldList ctors) where
  result : FirstOrderFieldList fields
  stock : ∀ ctor, Discrete.MeasureData (FirstOrder.fieldListSpace result ctor)

/-- The unit carrier's single point, the stock of a field position past the end,
which no tree reaches. -/
noncomputable def unitStock : Discrete.MeasureData (Space.discrete Unit) :=
  ⟨Measure.dirac _ (), Measure.SFinite.ofFinite (Measure.IsFinite.dirac _ ())⟩

noncomputable def inferAlgebra :
    Type.Fold.TyFold.Lazy.Algebra (fun ty => Option (Reference ty))
      (fun fields => Option (FieldsReference fields))
      (fun fields => Option (FieldListReference fields)) where
  unit := some ⟨.unit, ⟨Measure.dirac _ (), Measure.SFinite.ofFinite (Measure.IsFinite.dirac _ ())⟩⟩
  bool := some ⟨.bool, Discrete.discrete Countable.Enumeration.bool⟩
  atom := some ⟨.atom, Discrete.discrete Countable.Enumeration.string⟩
  nat := some ⟨.nat, Discrete.discrete Countable.Enumeration.nat⟩
  real := fun domain => some ⟨.real domain, Real.refined domain⟩
  index := fun shape =>
    some ⟨.index shape, Discrete.discrete (Countable.Enumeration.shapeIndex shape)⟩
  product := fun _ _ first second => do
    let first ← first ()
    let second ← second ()
    return ⟨.product first.result second.result, first.stock.product second.stock⟩
  sum := fun _ _ first second => do
    let first ← first ()
    let second ← second ()
    return ⟨.sum first.result second.result, first.stock.sum second.stock⟩
  tensor := fun shape _ entry => do
    let entry ← entry ()
    return ⟨.tensor shape entry.result, entry.stock.tensor shape⟩
  arrow := fun _ _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun children _ sort selected => do
    let selected ← selected ()
    let measures := fun sort (ctor : (Type.Children.signature children).Ctor sort) =>
      (selected.stock sort ctor.val).measure
    let finite := fun sort (ctor : (Type.Children.signature children).Ctor sort) =>
      (selected.stock sort ctor.val).finite
    return ⟨.data sort selected.result,
      ⟨TreeSpace.reference (Type.Children.fibreCode children) measures finite sort,
        Measure.SFinite.reference (Type.Children.fibreCode children) measures finite sort⟩⟩
  fieldsNil := some ⟨.nil, fun _ _ => unitStock⟩
  fieldsCons := fun _ _ head tail => do
    let head ← head ()
    let tail ← tail ()
    return ⟨.cons head.result tail.result, fun sort ctor => match sort with
      | 0 => head.stock ctor
      | sort + 1 => tail.stock sort ctor⟩
  listNil := some ⟨.nil, fun _ => unitStock⟩
  listCons := fun _ _ head tail => do
    let head ← head ()
    let tail ← tail ()
    return ⟨.cons head.result tail.result, fun ctor => match ctor with
      | 0 => head.stock
      | ctor + 1 => tail.stock ctor⟩

@[trust_claim] noncomputable def infer (ty : Type.Ty) : Option (Reference ty) :=
  Type.Fold.TyFold.Lazy.walk inferAlgebra ty

@[trust_claim] noncomputable def inferFields {children : Type.Children}
    (fields : Type.Fields children) : Option (FieldsReference fields) :=
  Type.Fold.TyFold.Lazy.walkFields inferAlgebra fields

@[trust_claim] noncomputable def inferFieldList {ctors : List (List Nat)}
    (fields : Type.FieldList ctors) : Option (FieldListReference fields) :=
  Type.Fold.TyFold.Lazy.walkList inferAlgebra fields

run_meta Type.FoldStep.addTyFoldUnfolding ``infer ``inferFields ``inferFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold.Lazy

/-- The chosen measure is constant at the request's actual parameter source. -/
noncomputable def stockReference {α : Type} {ty : Type.Ty} (source : Space α)
    (result : FirstOrder ty) (supported : (infer ty).isSome = true) : Kernel source result.space :=
  Kernel.const source ((infer ty).get supported).stock.measure

@[trust_claim] noncomputable def stockReferenceSFinite {α : Type} {ty : Type.Ty} (source : Space α)
    (result : FirstOrder ty) (supported : (infer ty).isSome = true) :
    Kernel.IsSFinite (stockReference source result supported) :=
  Kernel.IsSFinite.const source ((infer ty).get supported).stock.finite

end RePPL.Ch.Carrier.Stock
