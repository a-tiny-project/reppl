module

public import Probability.Relation.List
public import Probability.Tree.Map
public import RePPL.Ch.Exact.Check
public import RePPL.Ch.Carrier.Points
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

/-! # The evaluator's number representation

Church has one semantics, over the reals. The evaluator computes with exact
names of those reals, `Finite.base`: a term represents the real it denotes, and
every other carrier is shared or built from terms. Nothing rounds, so at a
numeric type representation is equality with the denotation.

`Represents` states that representation at every type, for a value together
with its certificate (`Cert`). At an arrow it is pointwise and partial: a
represented argument whose application the certificate accepts gives a
represented result. At a first-order type with trusted certificates it is the
graph of a function, `embed`, which carries a value to the real value it
names. `embedTable` pushes a table forward along `embed` and reads its weights
as the extended reals they denote: that is the measure a table represents.
-/

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation

open RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Syntax.FirstOrder hiding real
open Probability.Measure Probability.Real Probability.Real.Construction Probability.Discrete

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.treeRepresents_uniform_iff_lift
    {children : Type.Children} (fields : Type.Fields children)
    (Image : (sort : Nat) → (Type.Children.signature children).Ctor sort → Type)
    (relation : (sort : Nat) →
      (ctor : (Type.Children.signature children).Ctor sort) →
      fields.fieldDenote Core.base sort ctor.val →
      fields.cert sort ctor.val →
      Image sort ctor →
      Prop)
    (replacement : (sort ctor : Nat) → fields.cert sort ctor) {sort : Nat}
    (tree : (Type.Ty.data children fields sort).denote Core.base)
    (image : Probability.Tree (Type.Children.signature children) Image sort) :
    Check.Certificate.Cert.treeRepresents fields Image relation tree (fun _ => replacement) image ↔
      Probability.Tree.Lift
        (fun sort ctor field image => relation sort ctor field (replacement sort ctor.val) image)
        tree image := by
  induction tree with
  | node ctor field kids induction =>
      constructor
      · intro represented
        change Probability.Tree.Lift (fun sort (ctor : (Type.Children.signature children).Ctor sort) (field : fields.fieldDenote Core.base sort ctor.val × fields.cert sort ctor.val) image => relation sort ctor field.1 field.2 image)
          (.node ctor (field, replacement _ ctor.val) _) image at represented
        cases represented with
        | node _ root rest =>
            exact .node ctor root (fun index => (induction index _).mp (rest index))
      · intro represented
        cases represented with
        | node _ root rest =>
            exact .node ctor root (fun index => (induction index _).mpr (rest index))

mutual
/-- A value and its certificate represent a real value: a term the real it
denotes, equality at the shared discrete carriers, structure elsewhere, and at
an arrow represented results wherever the certificate accepts a represented
argument. -/
def Represents :
    (ty : Type.Ty) →
      ty.denote Core.base →
      Check.Certificate.Cert ty →
      ty.denote Carrier.Base.base →
      Prop
  | .unit, exact, _, real => exact = real
  | .bool, exact, _, real => exact = real
  | .atom, exact, _, real => exact = real
  | .nat, exact, _, real => exact = real
  | .real _, exact, _, real => real = ⟨exact.val.denote, exact.property⟩
  | .index _, exact, _, real => exact = real
  | .product left right, exact, cert, real =>
      Represents left exact.1 cert.1 real.1 ∧ Represents right exact.2 cert.2 real.2
  | .sum left right, exact, cert, real =>
      match exact, real with
      | .inl exact, .inl real => Represents left exact cert.1 real
      | .inr exact, .inr real => Represents right exact cert.2 real
      | _, _ => False
  | .arrow argument result, exact, cert, real =>
      ∀ exactArgument argumentCert realArgument,
        Represents argument exactArgument argumentCert realArgument →
          ∀ resultCert,
            cert exactArgument argumentCert = some resultCert →
              Represents result (exact exactArgument) resultCert (real realArgument)
  | .tensor _ element, exact, cert, real =>
      ∀ index, Represents element (exact index) (cert index) (real index)
  | .thunk _ _, _, _, _ => False
  | .data _ fields _, exact, cert, real =>
      Check.Certificate.Cert.treeRepresents fields
        (fun sort ctor => fields.fieldDenote Carrier.Base.base sort ctor.val)
        (fun sort ctor => RepresentsFields fields sort ctor.val) exact cert real
def RepresentsFields :
    {children : Type.Children} →
      (fields : Type.Fields children) →
      (sort ctor : Nat) →
      fields.fieldDenote Core.base sort ctor →
      fields.cert sort ctor →
      fields.fieldDenote Carrier.Base.base sort ctor →
      Prop
  | _, .nil, _, _, _, _, _ => True
  | _, .cons head _, 0, ctor, exact, cert, real => RepresentsFieldList head ctor exact cert real
  | _, .cons _ tail, sort + 1, ctor, exact, cert, real =>
      RepresentsFields tail sort ctor exact cert real

def RepresentsFieldList :
    {ctors : List (List Nat)} →
      (fields : Type.FieldList ctors) →
      (ctor : Nat) →
      fields.fieldDenote Core.base ctor →
      fields.cert ctor →
      fields.fieldDenote Carrier.Base.base ctor →
      Prop
  | _, .nil, _, _, _, _ => True
  | _, .cons field _, 0, exact, cert, real => Represents field exact cert real
  | _, .cons _ tail, ctor + 1, exact, cert, real => RepresentsFieldList tail ctor exact cert real

end

/-- Environments are represented coordinatewise along the de Bruijn context. -/
def EnvRepresents :
    (context : Core.Ctx) →
      Core.Env Core.base context →
      Check.EnvCert context →
      Core.Env Carrier.Base.base context →
      Prop
  | [], _, _, _ => True
  | ty :: context, exact, certs, real =>
      Represents ty exact.1 certs.1 real.1 ∧ EnvRepresents context exact.2 certs.2 real.2

/-- Argument tuples are represented componentwise, like environments. -/
def ArgsRepresents :
    (types : List Type.Ty) →
      Core.Args.Denote Core.base types →
      Check.ArgsCert types →
      Core.Args.Denote Carrier.Base.base types →
      Prop
  | [], _, _, _ => True
  | ty :: types, exact, certs, real =>
      Represents ty exact.1 certs.1 real.1 ∧ ArgsRepresents types exact.2 certs.2 real.2

@[trust_claim] theorem lookup_represents {context : Core.Ctx} {ty : Type.Ty}
    (boundVar : Core.Var context ty) (exact : Core.Env Core.base context)
    (certs : Check.EnvCert context) (real : Core.Env Carrier.Base.base context)
    (represented : EnvRepresents context exact certs real) :
    Represents ty (boundVar.get Core.base exact) (Check.Var.cert boundVar certs)
      (boundVar.get Carrier.Base.base real) := by
  induction boundVar with
  | head => exact represented.1
  | tail boundVar induction => exact induction exact.2 certs.2 real.2 represented.2

/-! ### Certificates of function-free types

A type without a function makes no comparison after its value is computed, so
which certificate a value of it carries does not matter. -/

private def certIrrelevantAlgebra :
    Type.Fold.TyFold.Algebra
      (fun ty =>
        Check.functional ty = false →
          ∀ exact (cert other : Check.Certificate.Cert ty) real,
            Represents ty exact cert real → Represents ty exact other real)
      (fun fields =>
        Check.functionalFields fields = false →
          ∀ sort ctor exact cert other real,
            RepresentsFields fields sort ctor exact cert real →
              RepresentsFields fields sort ctor exact other real)
      (fun fields =>
        Check.functionalFieldList fields = false →
          ∀ ctor exact cert other real,
            RepresentsFieldList fields ctor exact cert real →
              RepresentsFieldList fields ctor exact other real) where
  unit := fun _ _ _ _ _ represented => represented
  bool := fun _ _ _ _ _ represented => represented
  atom := fun _ _ _ _ _ represented => represented
  nat := fun _ _ _ _ _ represented => represented
  real := fun _ _ _ _ _ _ represented => represented
  index := fun _ _ _ _ _ _ represented => represented
  thunk := fun _ _ _ _ _ _ _ _ represented => represented
  arrow := by intro argument result _ _ plain; cases plain
  product := fun left right first second plain exact cert other real represented => by
    have plain : (Check.functional left || Check.functional right) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    exact ⟨first plain.1 _ _ _ _ represented.1, second plain.2 _ _ _ _ represented.2⟩
  sum := fun left right first second plain exact cert other real represented => by
    have plain : (Check.functional left || Check.functional right) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    cases exact <;> cases real
    · exact first plain.1 _ _ _ _ represented
    · exact represented.elim
    · exact represented.elim
    · exact second plain.2 _ _ _ _ represented
  tensor := fun _ _ entry plain _ _ _ _ represented index => entry plain _ _ _ _ (represented index)
  data := fun _ fields _ rest plain exact cert other real represented =>
    Check.Certificate.Cert.treeRepresents_cert_irrelevant fields _ _
      (fun sort ctor => rest plain sort ctor.val) exact cert other real represented
  fieldsNil := fun _ _ _ _ _ _ _ represented => represented
  fieldsCons := fun head tail first rest plain sort => by
    have plain : (Check.functionalFieldList head || Check.functionalFields tail) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    cases sort with
    | zero => exact first plain.1
    | succ sort => exact rest plain.2 sort
  listNil := fun _ _ _ _ _ _ represented => represented
  listCons := fun field tail first rest plain ctor => by
    have plain : (Check.functional field || Check.functionalFieldList tail) = false := plain
    have plain := Bool.or_eq_false_iff.mp plain
    cases ctor with
    | zero => exact first plain.1
    | succ ctor => exact rest plain.2 ctor

theorem represents_cert_irrelevant (ty : Type.Ty) (plain : Check.functional ty = false)
    (exact : ty.denote Core.base) (cert other : Check.Certificate.Cert ty)
    (real : ty.denote Carrier.Base.base) (represented : Represents ty exact cert real) :
    Represents ty exact other real :=
  Type.Fold.TyFold.walk certIrrelevantAlgebra ty plain exact cert other real represented

/-! ### Keys

A key type names no numeric carrier, so its two denotations are the same
nested products, sums, and tables of shared discrete values. `recast` reads a
real key as the value it already is, which is what a memo table's embedding
precomposes with. -/

mutual
/-- A key read back from the continuous carrier. Every leaf is the identity. -/
def recast : {ty : Type.Ty} → Core.Key ty → ty.denote Carrier.Base.base → ty.denote Core.base
  | _, .unit, value => value
  | _, .bool, value => value
  | _, .nat, value => value
  | _, .index _, value => value
  | _, .product left right, value => (recast left value.1, recast right value.2)
  | _, .sum left right, value =>
      match value with
      | .inl value => .inl (recast left value)
      | .inr value => .inr (recast right value)
  | _, .tensor _ element, value => fun index => recast element (value index)
  | _, .data (children := children) _ keys, value =>
      Probability.Tree.mapFields
        (fun sort (ctor : (Type.Children.signature children).Ctor sort) field =>
          recastFields keys sort ctor.val field)
        value
/-- A key's constructor field read back, by sort and constructor position. -/
def recastFields :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      Core.KeyFields fields →
      (sort ctor : Nat) →
      fields.fieldDenote Carrier.Base.base sort ctor →
      fields.fieldDenote Core.base sort ctor
  | _, _, .nil, _, _, value => value
  | _, _, .cons head _, 0, ctor, value => recastFieldList head ctor value
  | _, _, .cons _ tail, sort + 1, ctor, value => recastFields tail sort ctor value
/-- A key's constructor field read back, by position. -/
def recastFieldList :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      Core.KeyFieldList fields →
      (ctor : Nat) →
      fields.fieldDenote Carrier.Base.base ctor →
      fields.fieldDenote Core.base ctor
  | _, _, .nil, _, value => value
  | _, _, .cons key _, 0, value => recast key value
  | _, _, .cons _ tail, ctor + 1, value => recastFieldList tail ctor value
end

/-- The key grammar of a first-order arrow, recovered from the type. The
evidence rules out a type the grammar refuses. -/
def arrowKey {key result : Type.Ty} (evidence : FirstOrder (ty% key → result)) : Core.Key key :=
  match found : Core.Key.infer key with
  | some keyEvidence => keyEvidence
  | none =>
      False.elim (by
        cases evidence with
        | memo keyEvidence _ =>
            rw [Core.Key.infer_eq keyEvidence] at found
            cases found)

mutual
/-- The real value a first-order value names. -/
noncomputable def embed :
    {ty : Type.Ty} → FirstOrder ty → ty.denote Core.base → ty.denote Carrier.Base.base
  | .unit, _, value => value
  | .bool, _, value => value
  | .atom, _, value => value
  | .nat, _, value => value
  | .real _, _, value => ⟨value.val.denote, value.property⟩
  | .index _, _, value => value
  | .product _ _, evidence, value =>
      (embed evidence.product_left value.1, embed evidence.product_right value.2)
  | .sum _ _, evidence, value =>
      match value with
      | .inl value => .inl (embed evidence.sum_left value)
      | .inr value => .inr (embed evidence.sum_right value)
  | .tensor _ _, evidence, value => fun index => embed evidence.tensor_element (value index)
  | .arrow _ _, evidence, table =>
      fun key => embed evidence.memo_result (table (recast (arrowKey evidence) key))
  | .thunk _ _, evidence, _ => False.elim (by cases evidence)
  | .data children fields _, evidence, value =>
      Probability.Tree.mapFields
        (fun sort (ctor : (Type.Children.signature children).Ctor sort) field =>
          embedFields fields evidence.data_fields sort ctor.val field)
        value
/-- The real value a first-order constructor field names, by sort and
constructor position. -/
noncomputable def embedFields :
    {children : Type.Children} →
      (fields : Type.Fields children) →
      FirstOrderFields fields →
      (sort ctor : Nat) →
      fields.fieldDenote Core.base sort ctor →
      fields.fieldDenote Carrier.Base.base sort ctor
  | _, .nil, _, _, _, value => value
  | _, .cons head _, evidence, 0, ctor, value => embedFieldList head evidence.head ctor value
  | _, .cons _ tail, evidence, sort + 1, ctor, value =>
      embedFields tail evidence.tail sort ctor value
/-- The real value a first-order constructor field names, by position. -/
noncomputable def embedFieldList :
    {ctors : List (List Nat)} →
      (fields : Type.FieldList ctors) →
      FirstOrderFieldList fields →
      (ctor : Nat) →
      fields.fieldDenote Core.base ctor →
      fields.fieldDenote Carrier.Base.base ctor
  | _, .nil, _, _, value => value
  | _, .cons _ _, evidence, 0, value => embed evidence.head value
  | _, .cons _ tail, evidence, ctor + 1, value => embedFieldList tail evidence.tail ctor value
end

/-- The real environment a first-order environment names. -/
noncomputable def embedEnv :
    {context : Core.Ctx} →
      FirstOrderContext context →
      Core.Env Core.base context →
      Core.Env Carrier.Base.base context
  | [], _, _ => ()
  | _ :: _, evidence, environment =>
      (embed evidence.1 environment.1, embedEnv evidence.2 environment.2)

/-- The measure a table represents: its values pushed forward along `embed`,
and each weight read as the extended real it denotes. -/
noncomputable def embedTable {ty : Type.Ty} (evidence : FirstOrder ty)
    (table : Table (ty.denote Core.base)) : Measure evidence.space :=
  (table.map (embed evidence)).toMeasure evidence.space

@[trust_claim] theorem embedTable_univ {ty : Type.Ty} (evidence : FirstOrder ty)
    (table : Table (ty.denote Core.base)) :
    embedTable evidence table Set.univ = ENNReal.finite table.total.denote := by
  unfold embedTable
  rw [Table.toMeasure_univ, Table.total_map]

/-! ### Representation is the graph of the embedding at first order -/

mutual
@[trust_claim] theorem embed_recast :
    {ty : Type.Ty} →
      (key : Core.Key ty) →
      (evidence : FirstOrder ty) →
      (value : ty.denote Carrier.Base.base) →
      embed evidence (recast key value) = value
  | _, .unit, _, _ => rfl
  | _, .bool, _, _ => rfl
  | _, .nat, _, _ => rfl
  | _, .index _, _, _ => rfl
  | _, .product left right, _, value =>
      Prod.ext (embed_recast left _ value.1) (embed_recast right _ value.2)
  | _, .sum left right, evidence, value => by
      cases value with
      | inl value => exact congrArg Sum.inl (embed_recast left _ value)
      | inr value => exact congrArg Sum.inr (embed_recast right _ value)
  | _, .tensor _ element, evidence, value => by
      funext index
      exact embed_recast element _ (value index)
  | _, .data (children := children) _ keys, evidence, value =>
      Probability.Tree.mapFields_inverse
        (fun sort (ctor : (Type.Children.signature children).Ctor sort) field =>
          embed_recastFields keys evidence.data_fields sort ctor.val field)
        value
theorem embed_recastFields :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      (keys : Core.KeyFields fields) →
      (evidence : FirstOrderFields fields) →
      (sort ctor : Nat) →
      (value : fields.fieldDenote Carrier.Base.base sort ctor) →
      embedFields fields evidence sort ctor (recastFields keys sort ctor value) = value
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .cons head _, evidence, 0, ctor, value =>
      embed_recastFieldList head evidence.head ctor value
  | _, _, .cons _ tail, evidence, sort + 1, ctor, value =>
      embed_recastFields tail evidence.tail sort ctor value
theorem embed_recastFieldList :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      (keys : Core.KeyFieldList fields) →
      (evidence : FirstOrderFieldList fields) →
      (ctor : Nat) →
      (value : fields.fieldDenote Carrier.Base.base ctor) →
      embedFieldList fields evidence ctor (recastFieldList keys ctor value) = value
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons key _, evidence, 0, value => embed_recast key evidence.head value
  | _, _, .cons _ tail, evidence, ctor + 1, value =>
      embed_recastFieldList tail evidence.tail ctor value
end

mutual
@[trust_claim] theorem recast_embed :
    {ty : Type.Ty} →
      (key : Core.Key ty) →
      (evidence : FirstOrder ty) →
      (value : ty.denote Core.base) →
      recast key (embed evidence value) = value
  | _, .unit, _, _ => rfl
  | _, .bool, _, _ => rfl
  | _, .nat, _, _ => rfl
  | _, .index _, _, _ => rfl
  | _, .product left right, _, value =>
      Prod.ext (recast_embed left _ value.1) (recast_embed right _ value.2)
  | _, .sum left right, evidence, value => by
      cases value with
      | inl value => exact congrArg Sum.inl (recast_embed left _ value)
      | inr value => exact congrArg Sum.inr (recast_embed right _ value)
  | _, .tensor _ element, evidence, value => by
      funext index
      exact recast_embed element _ (value index)
  | _, .data (children := children) _ keys, evidence, value =>
      Probability.Tree.mapFields_inverse
        (fun sort (ctor : (Type.Children.signature children).Ctor sort) field =>
          recast_embedFields keys evidence.data_fields sort ctor.val field)
        value
theorem recast_embedFields :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      (keys : Core.KeyFields fields) →
      (evidence : FirstOrderFields fields) →
      (sort ctor : Nat) →
      (value : fields.fieldDenote Core.base sort ctor) →
      recastFields keys sort ctor (embedFields fields evidence sort ctor value) = value
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .cons head _, evidence, 0, ctor, value =>
      recast_embedFieldList head evidence.head ctor value
  | _, _, .cons _ tail, evidence, sort + 1, ctor, value =>
      recast_embedFields tail evidence.tail sort ctor value
theorem recast_embedFieldList :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      (keys : Core.KeyFieldList fields) →
      (evidence : FirstOrderFieldList fields) →
      (ctor : Nat) →
      (value : fields.fieldDenote Core.base ctor) →
      recastFieldList keys ctor (embedFieldList fields evidence ctor value) = value
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons key _, evidence, 0, value => recast_embed key evidence.head value
  | _, _, .cons _ tail, evidence, ctor + 1, value =>
      recast_embedFieldList tail evidence.tail ctor value
end

mutual
/-- A key type holds no function. -/
theorem Key.functional_false : {ty : Type.Ty} → Core.Key ty → Check.functional ty = false
  | _, .unit | _, .bool | _, .nat | _, .index _ => rfl
  | _, .product left right => by
      simp only [Check.functional, Key.functional_false left, Key.functional_false right,
        Bool.or_self]
  | _, .sum left right => by
      simp only [Check.functional, Key.functional_false left, Key.functional_false right,
        Bool.or_self]
  | _, .tensor _ element => by simpa only [Check.functional] using Key.functional_false element
  | _, .data _ keys => KeyFields.functional_false keys
/-- A key declaration's fields hold no function. -/
theorem KeyFields.functional_false :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      Core.KeyFields fields →
      Check.functionalFields fields = false
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
      simp only [Check.functionalFields, KeyFieldList.functional_false head,
        KeyFields.functional_false tail, Bool.or_self]
/-- A key sort's constructor fields hold no function. -/
theorem KeyFieldList.functional_false :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      Core.KeyFieldList fields →
      Check.functionalFieldList fields = false
  | _, _, .nil => rfl
  | _, _, .cons key tail => by
      simp only [Check.functionalFieldList, Key.functional_false key,
        KeyFieldList.functional_false tail, Bool.or_self]
end

mutual
/-- At a first-order type, a value with a trusted certificate represents
exactly its embedding. -/
@[trust_claim] theorem represents_iff_embed :
    {ty : Type.Ty} →
      (evidence : FirstOrder ty) →
      ∀ exact real,
        Represents ty exact (Check.Certificate.Cert.trusted ty) real ↔ real = embed evidence exact
  | _, .unit, _, _ => eq_comm
  | _, .bool, _, _ => eq_comm
  | _, .atom, _, _ => eq_comm
  | _, .nat, _, _ => eq_comm
  | _, .real _, _, _ => Iff.rfl
  | _, .index _, _, _ => eq_comm
  | _, .product left right, exact, real => by
      show (Represents _ exact.1 (Check.Certificate.Cert.trusted _) real.1 ∧
          Represents _ exact.2 (Check.Certificate.Cert.trusted _) real.2) ↔ real = (_, _)
      rw [represents_iff_embed left, represents_iff_embed right]
      exact ⟨fun ⟨first, second⟩ => Prod.ext first second,
        fun equal => ⟨congrArg Prod.fst equal, congrArg Prod.snd equal⟩⟩
  | _, .sum left right, exact, real => by
      cases exact with
      | inl exact =>
          cases real with
          | inl real =>
              show Represents _ exact (Check.Certificate.Cert.trusted _) real ↔ _
              rw [represents_iff_embed left]
              exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
          | inr real => exact ⟨False.elim, fun equal => nomatch equal⟩
      | inr exact =>
          cases real with
          | inl real => exact ⟨False.elim, fun equal => nomatch equal⟩
          | inr real =>
              show Represents _ exact (Check.Certificate.Cert.trusted _) real ↔ _
              rw [represents_iff_embed right]
              exact ⟨congrArg Sum.inr, Sum.inr.inj⟩
  | _, .tensor _ element, exact, real => by
      show (∀ index, Represents _ (exact index) (Check.Certificate.Cert.trusted _) (real index)) ↔ _
      simp only [represents_iff_embed element]
      exact ⟨funext, fun equal index => congrFun equal index⟩
  | _, .memo key result, exact, real => by
      have keyType := key.firstOrder
      have plain := Key.functional_false key
      show (∀ exactKey keyCert realKey,
          Represents _ exactKey keyCert realKey →
            ∀ resultCert,
              some (Check.Certificate.Cert.trusted _) = some resultCert →
                Represents _ (exact exactKey) resultCert (real realKey)) ↔ _
      constructor
      · intro agree
        funext realKey
        have keyRepresented : Represents _ (recast (arrowKey (.memo key result)) realKey)
            (Check.Certificate.Cert.trusted _) realKey :=
          (represents_iff_embed keyType _ _).mpr (embed_recast _ keyType realKey).symm
        exact (represents_iff_embed result _ _).mp (agree _ _ realKey keyRepresented _ rfl)
      · intro equal exactKey keyCert realKey keyRepresented resultCert trusted
        cases trusted
        have keyEqual := (represents_iff_embed keyType _ _).mp
          (represents_cert_irrelevant _ plain _ _ _ _ keyRepresented)
        subst keyEqual
        rw [represents_iff_embed result, equal]
        show embed result (exact (recast _ (embed keyType exactKey))) =
          embed result (exact exactKey)
        rw [recast_embed]
  | _, .data (children := children) (fields := fields) _ evidence, exact, real => by
      change Check.Certificate.Cert.treeRepresents fields _ _ exact (fun _ sort ctor =>
        (Check.Certificate.fields fields sort ctor).trusted) real ↔ _
      rw [Check.Certificate.Cert.treeRepresents_uniform_iff_lift]
      exact (Probability.Tree.lift_iff_mapFields
          (fun sort (ctor : (Type.Children.signature children).Ctor sort) field image =>
            (representsFields_iff_embed evidence sort ctor.val field image).trans eq_comm)
          exact real).trans
        eq_comm
theorem representsFields_iff_embed :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      (evidence : FirstOrderFields fields) →
      ∀ sort ctor exact real,
        RepresentsFields fields sort ctor exact (Check.Certificate.fields fields sort ctor).trusted
            real ↔ real = embedFields fields evidence sort ctor exact
  | _, _, .nil, _, _, _, _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | _, _, .cons head _, 0, ctor, exact, real => representsFieldList_iff_embed head ctor exact real
  | _, _, .cons _ tail, sort + 1, ctor, exact, real =>
      representsFields_iff_embed tail sort ctor exact real
theorem representsFieldList_iff_embed :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      (evidence : FirstOrderFieldList fields) →
      ∀ ctor exact real,
        RepresentsFieldList fields ctor exact (Check.Certificate.fieldList fields ctor).trusted
            real ↔ real = embedFieldList fields evidence ctor exact
  | _, _, .nil, _, _, _ => ⟨fun _ => rfl, fun _ => trivial⟩
  | _, _, .cons field _, 0, exact, real => represents_iff_embed field exact real
  | _, _, .cons _ tail, ctor + 1, exact, real => representsFieldList_iff_embed tail ctor exact real
end

/-- Every first-order environment with trusted certificates represents its
embedding. -/
@[trust_claim] theorem envRepresents_embedEnv :
    {context : Core.Ctx} →
      (environment : FirstOrderContext context) →
      (exact : Core.Env Core.base context) →
      EnvRepresents context exact (Check.EnvCert.trusted context) (embedEnv environment exact)
  | [], _, _ => trivial
  | _ :: _, environment, exact =>
      ⟨(represents_iff_embed environment.1 _ _).mpr rfl,
        envRepresents_embedEnv environment.2 exact.2⟩

end RePPL.Ch.Exact.Representation
