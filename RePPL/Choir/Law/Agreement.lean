module

public import RePPL.Choir.Dialect.Value
public import RePPL.Ch.Meaning.Space.Data
public import RePPL.Ch.Syntax.Type.Fold

@[expose] public section

/-! # A carrier's values against the space

`Agreement reading` relates a carrier's stored value to a point of the type's
space. It is fixed by the type at every constructor but two, which a `Reading`
supplies: what agreement means at an atomic type, and how an arrow's answer,
carrying the carrier's effect, is read against the point it should be. The
concrete table law and the symbolic law are its two readings. -/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

/-- What agreement leaves open for a carrier. `atomic` is read only at `unit`,
`bool`, `atom`, `nat`, `real` and `index`. -/
structure Reading (carrier : Dialect.Carrier) where
  atomic : (ty : Ty) → carrier.Value ty → (Meaning.Space.Types.space ty).Carrier → Prop
  answer : {α β : Type} → (α → β → Prop) → carrier.effect α → β → Prop

noncomputable def agreementAlgebra {carrier : Dialect.Carrier} (reading : Reading carrier) :
    TyFold.Algebra (fun ty => carrier.Value ty → (Meaning.Space.Types.space ty).Carrier → Prop)
      (fun fields =>
        (sort ctor : Nat) →
          carrier.FieldsValue fields sort ctor →
          (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier →
          Prop)
      (fun fields =>
        (ctor : Nat) →
          carrier.FieldListValue fields ctor →
          (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier →
          Prop) where
  unit := reading.atomic .unit
  bool := reading.atomic .bool
  atom := reading.atomic .atom
  nat := reading.atomic .nat
  real := fun d => reading.atomic (.real d)
  index := fun shape => reading.atomic (.index shape)
  product := fun _ _ left right value point => left value.1 point.1 ∧ right value.2 point.2
  sum := fun _ _ left right value point =>
    match value, point with
    | .inl value, .inl point => left value point
    | .inr value, .inr point => right value point
    | _, _ => False
  arrow := fun _ _ argument result value point =>
    ∀ storedArgument semanticArgument,
      argument storedArgument semanticArgument →
        ∀ answer, value storedArgument = some answer →
          reading.answer result answer (point semanticArgument)
  tensor := fun _ _ element value point => ∀ index, element (value index) (point index)
  thunk := fun _ _ _ value _ => value.elim
  data := fun children _ _ fields value point =>
    Probability.Tree.Lift
      (fun sort (ctor : (Children.signature children).Ctor sort) => fields sort ctor.val) value
      point
  fieldsNil := fun _ _ _ _ => True
  fieldsCons := fun _ _ head tail sort ctor value point =>
    match sort with
    | 0 => head ctor value point
    | sort + 1 => tail sort ctor value point
  listNil := fun _ _ _ => True
  listCons := fun _ _ field tail ctor value point =>
    match ctor with
    | 0 => field value point
    | ctor + 1 => tail ctor value point

noncomputable def Agreement {carrier : Dialect.Carrier} (reading : Reading carrier) (ty : Ty) :
    carrier.Value ty → (Meaning.Space.Types.space ty).Carrier → Prop :=
  TyFold.walk (agreementAlgebra reading) ty

noncomputable def AgreementFields {carrier : Dialect.Carrier} (reading : Reading carrier)
    {children : Children} (fields : Fields children) :
    (sort ctor : Nat) →
      carrier.FieldsValue fields sort ctor →
      (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier →
      Prop :=
  TyFold.walkFields (agreementAlgebra reading) fields

noncomputable def AgreementFieldList {carrier : Dialect.Carrier} (reading : Reading carrier)
    {ctors : List (List Nat)} (fields : FieldList ctors) :
    (ctor : Nat) →
      carrier.FieldListValue fields ctor →
      (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier →
      Prop :=
  TyFold.walkList (agreementAlgebra reading) fields

run_meta FoldStep.addTyFoldUnfolding ``Agreement ``AgreementFields ``AgreementFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

end RePPL.Choir.Law
