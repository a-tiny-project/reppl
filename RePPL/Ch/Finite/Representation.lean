import Problib.Relation.List
import RePPL.Ch.Finite.Check
import RePPL.Ch.Semantics.Points
import RePPL.Ch.TypeNotation
import Trust.Claim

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

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Real Problib.Real.Construction Problib.Probability

/-- A list of values with their certificates represents a list of real values
elementwise, a missing certificate read as `fallback`. -/
def ListRepresents {α γ β : Type} (relation : α → γ → β → Prop) (fallback : γ) :
    List α → List γ → List β → Prop
  | [], _, [] => True
  | value :: values, certs, real :: reals =>
      relation value (certs.headD fallback) real ∧
        ListRepresents relation fallback values certs.tail reals
  | _, _, _ => False

/-- A value and its certificate represent a real value: a term the real it
denotes, equality at the shared discrete carriers, structure elsewhere, and at
an arrow represented results wherever the certificate accepts a represented
argument. -/
def Represents : (ty : Ty) → ty.denote base → Cert ty → ty.denote Semantics.base → Prop
  | .unit, exact, _, real => exact = real
  | .bool, exact, _, real => exact = real
  | .atom, exact, _, real => exact = real
  | .nat, exact, _, real => exact = real
  | .real, exact, _, real => real = exact.denote
  | .nnreal, exact, _, real => real = exact.denote
  | .positive, exact, _, real => real = ⟨exact.val.denote, exact.property⟩
  | .unitInterval, exact, _, real => real = ⟨exact.val.denote, exact.property⟩
  | .index _, exact, _, real => exact = real
  | .product left right, exact, cert, real =>
      Represents left exact.1 cert.1 real.1 ∧ Represents right exact.2 cert.2 real.2
  | .sum left right, exact, cert, real => match exact, real with
      | .inl exact, .inl real => Represents left exact cert.1 real
      | .inr exact, .inr real => Represents right exact cert.2 real
      | _, _ => False
  | .arrow argument result, exact, cert, real =>
      ∀ exactArgument argumentCert realArgument,
        Represents argument exactArgument argumentCert realArgument →
          ∀ resultCert, cert exactArgument argumentCert = some resultCert →
            Represents result (exact exactArgument) resultCert (real realArgument)
  | .tensor _ element, exact, cert, real =>
      ∀ index, Represents element (exact index) (cert index) (real index)
  | .list element, exact, cert, real =>
      ListRepresents (Represents element) cert.1 exact cert.2 real
  | .thunk _ _, _, _, _ => False

/-- Environments are represented coordinatewise along the de Bruijn context. -/
def EnvRepresents : (context : Ctx) → Env base context → EnvCert context →
    Env Semantics.base context → Prop
  | [], _, _, _ => True
  | ty :: context, exact, certs, real =>
      Represents ty exact.1 certs.1 real.1 ∧ EnvRepresents context exact.2 certs.2 real.2

/-- Argument tuples are represented componentwise, like environments. -/
def ArgsRepresents : (types : List Ty) → Args.Denote base types → ArgsCert types →
    Args.Denote Semantics.base types → Prop
  | [], _, _, _ => True
  | ty :: types, exact, certs, real =>
      Represents ty exact.1 certs.1 real.1 ∧ ArgsRepresents types exact.2 certs.2 real.2

@[trust_claim] theorem lookup_represents {context : Ctx} {ty : Ty} (boundVar : Var context ty)
    (exact : Env base context) (certs : EnvCert context) (real : Env Semantics.base context)
    (represented : EnvRepresents context exact certs real) :
    Represents ty (boundVar.get base exact) (Var.cert boundVar certs)
      (boundVar.get Semantics.base real) := by
  induction boundVar with
  | head => exact represented.1
  | tail boundVar induction => exact induction exact.2 certs.2 real.2 represented.2

/-! ### Certificates of function-free types

A type without a function makes no comparison after its value is computed, so
which certificate a value of it carries does not matter. -/

theorem represents_cert_irrelevant : (ty : Ty) → functional ty = false →
    ∀ exact (cert other : Cert ty) real,
      Represents ty exact cert real → Represents ty exact other real
  | .unit, _, _, _, _, _, represented
  | .bool, _, _, _, _, _, represented
  | .atom, _, _, _, _, _, represented
  | .nat, _, _, _, _, _, represented
  | .real, _, _, _, _, _, represented
  | .nnreal, _, _, _, _, _, represented
  | .positive, _, _, _, _, _, represented
  | .unitInterval, _, _, _, _, _, represented
  | .index _, _, _, _, _, _, represented => represented
  | .thunk _ _, _, _, _, _, _, represented => represented
  | .arrow _ _, plain, _, _, _, _, _ => nomatch plain
  | .product left right, plain, exact, cert, other, real, represented => by
      simp only [functional, Bool.or_eq_false_iff] at plain
      exact ⟨represents_cert_irrelevant left plain.1 _ _ _ _ represented.1,
        represents_cert_irrelevant right plain.2 _ _ _ _ represented.2⟩
  | .sum left right, plain, exact, cert, other, real, represented => by
      simp only [functional, Bool.or_eq_false_iff] at plain
      cases exact <;> cases real
      · exact represents_cert_irrelevant left plain.1 _ _ _ _ represented
      · exact represented.elim
      · exact represented.elim
      · exact represents_cert_irrelevant right plain.2 _ _ _ _ represented
  | .tensor _ element, plain, _, _, _, _, represented => fun index =>
      represents_cert_irrelevant element plain _ _ _ _ (represented index)
  | .list element, plain, exact, cert, other, real, represented => by
      obtain ⟨fallback, certs⟩ := cert
      obtain ⟨otherFallback, otherCerts⟩ := other
      show ListRepresents _ otherFallback exact otherCerts real
      change ListRepresents _ fallback exact certs real at represented
      induction exact generalizing certs otherCerts real with
      | nil =>
          cases real with
          | nil => trivial
          | cons _ _ => exact represented.elim
      | cons head tail induction =>
          cases real with
          | nil => exact represented.elim
          | cons realHead realTail =>
              exact ⟨represents_cert_irrelevant element plain _ _ _ _ represented.1,
                induction _ _ _ represented.2⟩

/-! ### Keys

A key type names no numeric carrier, so its two denotations are the same
nested products, sums, and tables of shared discrete values. `recast` reads a
real key as the value it already is, which is what a memo table's embedding
precomposes with. -/

/-- A key read back from the continuous carrier. Every leaf is the identity. -/
def recast : {ty : Ty} → Key ty → ty.denote Semantics.base → ty.denote base
  | _, .unit, value => value
  | _, .bool, value => value
  | _, .nat, value => value
  | _, .index _, value => value
  | _, .product left right, value => (recast left value.1, recast right value.2)
  | _, .sum left right, value => match value with
      | .inl value => .inl (recast left value)
      | .inr value => .inr (recast right value)
  | _, .tensor _ element, value => fun index => recast element (value index)

/-- The key grammar of a first-order arrow, recovered from the type. The
evidence rules out a type the grammar refuses. -/
def arrowKey {key result : Ty} (evidence : FirstOrder (ty% key → result)) : Key key :=
  match found : Key.infer key with
  | some keyEvidence => keyEvidence
  | none => False.elim (by
      cases evidence with
      | memo keyEvidence _ =>
          rw [Key.infer_eq keyEvidence] at found
          cases found)

/-- The real value a first-order value names. -/
noncomputable def embed :
    {ty : Ty} → FirstOrder ty → ty.denote base → ty.denote Semantics.base
  | .unit, _, value => value
  | .bool, _, value => value
  | .atom, _, value => value
  | .nat, _, value => value
  | .real, _, value => value.denote
  | .nnreal, _, value => value.denote
  | .positive, _, value => ⟨value.val.denote, value.property⟩
  | .unitInterval, _, value => ⟨value.val.denote, value.property⟩
  | .index _, _, value => value
  | .product _ _, evidence, value =>
      (embed evidence.product_left value.1, embed evidence.product_right value.2)
  | .sum _ _, evidence, value => match value with
      | .inl value => .inl (embed evidence.sum_left value)
      | .inr value => .inr (embed evidence.sum_right value)
  | .tensor _ _, evidence, value => fun index => embed evidence.tensor_element (value index)
  | .list _, evidence, value => value.map (embed evidence.list_element)
  | .arrow _ _, evidence, table => fun key =>
      embed evidence.memo_result (table (recast (arrowKey evidence) key))
  | .thunk _ _, evidence, _ => False.elim (by cases evidence)

/-- The real environment a first-order environment names. -/
noncomputable def embedEnv : {context : Ctx} → FirstOrderContext context →
    Env base context → Env Semantics.base context
  | [], _, _ => ()
  | _ :: _, evidence, environment =>
      (embed evidence.1 environment.1, embedEnv evidence.2 environment.2)

/-- The measure a table represents: its values pushed forward along `embed`,
and each weight read as the extended real it denotes. -/
noncomputable def embedTable {ty : Ty} (evidence : FirstOrder ty)
    (table : Table (ty.denote base)) : Measure evidence.space :=
  (table.map (embed evidence)).toMeasure evidence.space

/-! ### Representation is the graph of the embedding at first order -/

@[trust_claim] theorem embed_recast : {ty : Ty} → (key : Key ty) → (evidence : FirstOrder ty) →
    (value : ty.denote Semantics.base) → embed evidence (recast key value) = value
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

@[trust_claim] theorem recast_embed : {ty : Ty} → (key : Key ty) → (evidence : FirstOrder ty) →
    (value : ty.denote base) → recast key (embed evidence value) = value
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

/-- A key type holds no function. -/
theorem Key.functional_false : {ty : Ty} → Key ty → functional ty = false
  | _, .unit | _, .bool | _, .nat | _, .index _ => rfl
  | _, .product left right => by
      simp only [functional, Key.functional_false left, Key.functional_false right, Bool.or_self]
  | _, .sum left right => by
      simp only [functional, Key.functional_false left, Key.functional_false right, Bool.or_self]
  | _, .tensor _ element => by
      simp only [functional]
      exact Key.functional_false element

private theorem listRepresents_iff {α γ β : Type} {relation : α → γ → β → Prop}
    (fallback : γ) (function : α → β)
    (graph : ∀ exact real, relation exact fallback real ↔ real = function exact) :
    (exact : List α) → (real : List β) →
      ListRepresents relation fallback exact [] real ↔ real = exact.map function
  | [], [] => ⟨fun _ => rfl, fun _ => trivial⟩
  | [], _ :: _ => ⟨False.elim, fun equal => nomatch equal⟩
  | _ :: _, [] => ⟨False.elim, fun equal => nomatch equal⟩
  | head :: tail, other :: rest => by
      show (relation head fallback other ∧ ListRepresents relation fallback tail [] rest) ↔ _
      rw [graph, listRepresents_iff fallback function graph tail rest, List.map_cons,
        List.cons.injEq]

/-- At a first-order type, a value with a trusted certificate represents
exactly its embedding. -/
@[trust_claim] theorem represents_iff_embed : {ty : Ty} → (evidence : FirstOrder ty) →
    ∀ exact real, Represents ty exact (Cert.trusted ty) real ↔ real = embed evidence exact
  | _, .unit, _, _ => eq_comm
  | _, .bool, _, _ => eq_comm
  | _, .atom, _, _ => eq_comm
  | _, .nat, _, _ => eq_comm
  | _, .real, _, _ => Iff.rfl
  | _, .nnreal, _, _ => Iff.rfl
  | _, .positive, _, _ => Iff.rfl
  | _, .unitInterval, _, _ => Iff.rfl
  | _, .index _, _, _ => eq_comm
  | _, .product left right, exact, real => by
      show (Represents _ exact.1 (Cert.trusted _) real.1 ∧
        Represents _ exact.2 (Cert.trusted _) real.2) ↔ real = (_, _)
      rw [represents_iff_embed left, represents_iff_embed right]
      exact ⟨fun ⟨first, second⟩ => Prod.ext first second,
        fun equal => ⟨congrArg Prod.fst equal, congrArg Prod.snd equal⟩⟩
  | _, .sum left right, exact, real => by
      cases exact with
      | inl exact =>
          cases real with
          | inl real =>
              show Represents _ exact (Cert.trusted _) real ↔ _
              rw [represents_iff_embed left]
              exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
          | inr real => exact ⟨False.elim, fun equal => nomatch equal⟩
      | inr exact =>
          cases real with
          | inl real => exact ⟨False.elim, fun equal => nomatch equal⟩
          | inr real =>
              show Represents _ exact (Cert.trusted _) real ↔ _
              rw [represents_iff_embed right]
              exact ⟨congrArg Sum.inr, Sum.inr.inj⟩
  | _, .tensor _ element, exact, real => by
      show (∀ index, Represents _ (exact index) (Cert.trusted _) (real index)) ↔ _
      simp only [represents_iff_embed element]
      exact ⟨funext, fun equal index => congrFun equal index⟩
  | _, .list elementType, exact, real =>
      listRepresents_iff _ (embed elementType) (represents_iff_embed elementType) exact real
  | _, .memo key result, exact, real => by
      have keyType := key.countable.firstOrder
      have plain := Key.functional_false key
      show (∀ exactKey keyCert realKey, Represents _ exactKey keyCert realKey →
          ∀ resultCert, some (Cert.trusted _) = some resultCert →
            Represents _ (exact exactKey) resultCert (real realKey)) ↔ _
      constructor
      · intro agree
        funext realKey
        have keyRepresented : Represents _ (recast (arrowKey (.memo key result)) realKey)
            (Cert.trusted _) realKey :=
          (represents_iff_embed keyType _ _).mpr (embed_recast _ keyType realKey).symm
        exact (represents_iff_embed result _ _).mp
          (agree _ _ realKey keyRepresented _ rfl)
      · intro equal exactKey keyCert realKey keyRepresented resultCert trusted
        cases trusted
        have keyEqual := (represents_iff_embed keyType _ _).mp
          (represents_cert_irrelevant _ plain _ _ _ _ keyRepresented)
        subst keyEqual
        rw [represents_iff_embed result, equal]
        show embed result (exact (recast _ (embed keyType exactKey))) =
          embed result (exact exactKey)
        rw [recast_embed]

/-- Every first-order environment with trusted certificates represents its
embedding. -/
@[trust_claim] theorem envRepresents_embedEnv : {context : Ctx} → (environment : FirstOrderContext context) →
    (exact : Env base context) →
      EnvRepresents context exact (EnvCert.trusted context) (embedEnv environment exact)
  | [], _, _ => trivial
  | _ :: _, environment, exact =>
      ⟨(represents_iff_embed environment.1 _ _).mpr rfl,
        envRepresents_embedEnv environment.2 exact.2⟩

end RePPL.Ch.Finite
