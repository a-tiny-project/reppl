module
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Exact.Representation.Free
public import RePPL.Ch.Exact.Check.Enumeration
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.Trust

open RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Probability.Measure Probability.Real Probability.Discrete

private def fullRepresentsAlgebra :
    Type.Fold.TyFold.Algebra
      (fun ty =>
        ∀ value cert real,
          Check.Certificate.Cert.full ty value cert = true →
            Represents ty value cert real →
            Represents ty value (Check.Certificate.Cert.trusted ty) real)
      (fun fields =>
        ∀ sort ctor value cert real,
          Check.Certificate.Cert.fullFields fields sort ctor value cert = true →
            RepresentsFields fields sort ctor value cert real →
            RepresentsFields fields sort ctor value
              (Check.Certificate.fields fields sort ctor).trusted real)
      (fun fields =>
        ∀ ctor value cert real,
          Check.Certificate.Cert.fullFieldList fields ctor value cert = true →
            RepresentsFieldList fields ctor value cert real →
            RepresentsFieldList fields ctor value (Check.Certificate.fieldList fields ctor).trusted
              real) where
  unit := fun _ _ _ _ represented => represented
  bool := fun _ _ _ _ represented => represented
  atom := fun _ _ _ _ represented => represented
  nat := fun _ _ _ _ represented => represented
  real := fun _ _ _ _ _ represented => represented
  index := fun _ _ _ _ _ represented => represented
  thunk := fun _ _ _ _ _ _ _ represented => represented
  product := fun left right first second value cert real full represented => by
    change (Check.Certificate.Cert.full left value.1 cert.1 && Check.Certificate.Cert.full right value.2 cert.2) = true at full
    simp only [Bool.and_eq_true] at full
    exact ⟨first _ _ _ full.1 represented.1, second _ _ _ full.2 represented.2⟩
  sum := fun left right first second value cert real full represented => by
    cases value with
    | inl value =>
        cases real with
        | inl real =>
            change Check.Certificate.Cert.full left value cert.1 = true at full
            exact first value cert.1 real full represented
        | inr _ => exact represented.elim
    | inr value =>
        cases real with
        | inl _ => exact represented.elim
        | inr real =>
            change Check.Certificate.Cert.full right value cert.2 = true at full
            exact second value cert.2 real full represented
  arrow := fun argument result _ resultIH function cert real full represented => by
    intro exactArgument argumentCert realArgument argumentRepresented resultCert trusted
    cases trusted
    change (match Core.Key.infer argument with
      | none => false
      | some key => match Check.enumerate key with
        | none => false
        | some keys => keys.all fun point => match cert point (Check.Certificate.Cert.default argument) with
          | some resultCert => Check.Certificate.Cert.full result (function point) resultCert
          | none => false) = true at full
    split at full
    · cases full
    · rename_i key _
      split at full
      · cases full
      · rename_i keys listed
        have member := (Check.Enumeration.enumerate_lists key listed).complete exactArgument
        have point := List.all_eq_true.mp full exactArgument member
        split at point
        · rename_i pointCert pointFound
          have keyRepresented := represents_cert_irrelevant argument (Key.functional_false key) _ _
            (Check.Certificate.Cert.default argument) _ argumentRepresented
          exact resultIH _ pointCert _ point
            (represented exactArgument _ realArgument keyRepresented pointCert pointFound)
        · cases point
  tensor := fun shape element entry value cert real full represented => by
    intro index
    cases plain : Check.functional element
    · exact represents_cert_irrelevant element plain _ _ _ _ (represented index)
    · change (!Check.functional element || (Type.Shape.enumerate shape).all fun index =>
        Check.Certificate.Cert.full element (value index) (cert index)) = true at full
      simp only [plain, Bool.not_true, Bool.false_or] at full
      exact entry _ _ _ (List.all_eq_true.mp full index (Type.Shape.mem_enumerate _ index))
        (represented index)
  data := fun _ fields _ rest value cert real full represented =>
    Check.Certificate.Cert.treeRepresents_replace fields _ _
      (fun sort ctor value cert =>
        Check.Certificate.Cert.fullFields fields sort ctor.val value cert = true)
      (fun sort ctor => (Check.Certificate.fields fields sort ctor).trusted)
      (fun sort ctor => rest sort ctor.val) value cert real
      ((Check.Certificate.Cert.treeFull_iff_all fields _ value cert).mp full) represented
  fieldsNil := fun _ _ _ _ _ _ represented => represented
  fieldsCons := fun _ _ head tail sort => by
    cases sort with
    | zero => exact head
    | succ sort => exact tail sort
  listNil := fun _ _ _ _ _ represented => represented
  listCons := fun _ _ field tail ctor => by
    cases ctor with
    | zero => exact field
    | succ ctor => exact tail ctor

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.represents_trusted_of_full
    (ty : Type.Ty) (value : ty.denote Core.base) (cert : Check.Certificate.Cert ty)
    (real : ty.denote Carrier.Base.base) (full : Check.Certificate.Cert.full ty value cert = true)
    (represented : Represents ty value cert real) :
    Represents ty value (Check.Certificate.Cert.trusted ty) real :=
  Type.Fold.TyFold.walk fullRepresentsAlgebra ty value cert real full represented

@[trust_claim] theorem eval_embed {context : Core.Ctx} {ty : Type.Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (value : context ⊢ ty)
    (pure : Core.Pure value) (exact : Core.Env Core.base context)
    (accepted : Check.accepts value pure exact = true) :
    value.eval Carrier.Base.base pure (embedEnv environment exact) =
      embed result (value.eval Core.base pure exact) := by
  obtain ⟨cert, found, full | free⟩ := Check.accepts_cases accepted
  · have represented := Value.eval_represents value pure exact (Check.EnvCert.trusted context)
      (embedEnv environment exact) (envRepresents_embedEnv environment exact) cert found
    exact (represents_iff_embed result _ _).mp
      (Check.Certificate.Cert.represents_trusted_of_full _ _ cert _ full represented)
  · exact (represents_iff_embed result _ _).mp (Free.represents_trusted_of_comparisonFree value pure
      free exact (embedEnv environment exact) (envRepresents_embedEnv environment exact))

end RePPL.Ch.Exact.Representation.Trust
