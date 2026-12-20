module

public import RePPL.Choir.Law.Agreement

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Agreement

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

abbrev AtomicRelation :=
  (ty : Ty) → ty.denote Exact.Core.base → (Meaning.Space.Types.space ty).Carrier → Prop

/-- The table law's reading: an atomic value agrees by `atomic`, and an answer
carries no effect. -/
noncomputable abbrev reading (atomic : AtomicRelation) : Law.Reading Dialect.carrier where
  atomic
    | .unit => atomic .unit
    | .bool => atomic .bool
    | .atom => atomic .atom
    | .nat => atomic .nat
    | .real d => atomic (.real d)
    | .index shape => atomic (.index shape)
    | _ => fun _ _ => False
  answer related := related

noncomputable abbrev _root_.RePPL.Choir.Law.Table.Agreement (atomic : AtomicRelation) (ty : Ty) :
    Dialect.Value ty → (Meaning.Space.Types.space ty).Carrier → Prop :=
  Law.Agreement (reading atomic) ty

noncomputable abbrev AgreementFields (atomic : AtomicRelation) {children : Children}
    (fields : Fields children) :
    (sort ctor : Nat) →
      Dialect.Value.FieldsValue fields sort ctor →
      (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier →
      Prop :=
  Law.AgreementFields (reading atomic) fields

noncomputable abbrev AgreementFieldList (atomic : AtomicRelation) {ctors : List (List Nat)}
    (fields : FieldList ctors) :
    (ctor : Nat) →
      Dialect.Value.FieldListValue fields ctor →
      (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier →
      Prop :=
  Law.AgreementFieldList (reading atomic) fields

end RePPL.Choir.Law.Table.Agreement
