module

public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Core.Rules
public import RePPL.Ch.Carrier.Stock
public import RePPL.Ch.Meaning.FirstOrder.Measure
public import RePPL.Ch.Meaning.FirstOrder.Weight
public import RePPL.Ch.Meaning.Safe.Rules
public import Probability.QuasiBorel.SFinite.Weight
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-!
# Density at the law

`densityWith` asks for a density of the target's law against a reference law
at each parameter: a weight over a value and a parameter whose section at each
parameter reweights the reference to the target's law at the encoded
environment (`SFinite.weight`). It is stated on the general meaning, at any
context and any result type, and the reference is any s-finite quasi-Borel
law at each parameter.

The weight is one map over values and parameters. A proposal's parameters
include a state, so its density is jointly a weight on a state and its
successor.

Delivery is the request's parameter, and a consumer that reads only the
weight and its equation (`target_eq`) serves every delivery. A scalar delivers
its finite value at every value beside each encoded environment
(`scalarDelivery`, `densityAt`); it is pure code with no first-order premise
on its context. Code delivers the weight its law is the Dirac law at
(`codeDelivery`, `densityCodeAt`), and that weight is the only one it delivers
(`codeDelivery_witness`).

An answer at one encoding answers at any encoding that factors through it
(`reindex`, `codeReindex`): the parameters of a request are not tied to one
space. A program beneath a binder it does not read has the same density, with
the binder's value among the parameters (`weaken`, `codeWeaken`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Law

open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types

variable {context : Ctx} {result : Ty} {X Y : Core.Law.QSpace}

/-- The weight a scalar delivers: its finite value at every point. -/
noncomputable def scalarWeight {context : Ctx}
    (scalar : Exact.Law.Continuous.Law.Scalar context) :
    Hom (environment context) SFinite.weightSpace :=
  Hom.comp finiteWeight scalar.eval

/-- A weight over a value and a parameter, read at one parameter as a weight
on values. -/
noncomputable def sectionWeight
    (density : Hom (Space.product (space result) X) SFinite.weightSpace) (x : X.Carrier) :
    Hom (space result) SFinite.weightSpace :=
  Hom.comp density
    (Space.pair (Hom.identity (space result)) (Hom.constant (space result) X x))

/-- Density delivery as a pure scalar over the value and the environment,
realizing a weight by its finite value at every value beside each encoded
environment. -/
noncomputable def scalarDelivery (encode : Hom X (environment context)) (result : Ty) :
    Core.Request.Interface (Hom (Space.product (space result) X) SFinite.weightSpace) where
  Exhibit := Exact.Law.Continuous.Law.Scalar (result :: context)
  realizes exhibit witness :=
    ∀ x value, ENNReal.finite (exhibit.eval (value, encode x)) = witness (value, x)

/-- Density delivery as probability code over the value and the environment,
realizing a weight where its law is the Dirac law at that weight's finite
value, at every value beside each encoded environment. -/
noncomputable def codeDelivery (encode : Hom X (environment context)) (result : Ty) :
    Core.Request.Interface (Hom (Space.product (space result) X) SFinite.weightSpace) where
  Exhibit := Code (result :: context) .prob (.real .nonneg)
  realizes code witness :=
    ∃ safe : Safe code Measure.Set.univ,
      ∀ x value, ∃ weight : (space (.real .nonneg)).Carrier,
        Safe.Meaning.meaning code safe (value, encode x) =
            Space.Monad.Laws.unit .prob (space (.real .nonneg)) weight ∧
          ENNReal.finite weight = witness (value, x)

/-- Code delivers one weight: the witness at a point is the finite value of
any weight the code's law is the Dirac law at. -/
@[trust_claim] theorem codeDelivery_witness {encode : Hom X (environment context)}
    {code : Code (result :: context) .prob (.real .nonneg)}
    {witness : Hom (Space.product (space result) X) SFinite.weightSpace}
    (realizes : (codeDelivery encode result).realizes code witness)
    {safe : Safe code Measure.Set.univ} {x : X.Carrier} {value : (space result).Carrier}
    {weight : (space (.real .nonneg)).Carrier}
    (law : Safe.Meaning.meaning code safe (value, encode x) =
      Space.Monad.Laws.unit .prob (space (.real .nonneg)) weight) :
    witness (value, x) = ENNReal.finite weight :=
  realizes.elim fun _ each =>
    (each x value).elim fun _ held =>
      held.2.symm.trans
        (congrArg ENNReal.finite (FirstOrder.Values.unit_weight_injective (held.1.symm.trans law)))

/-- Request a density against a reference law at the environments an encoding
reaches, through a delivery. -/
noncomputable def densityWith
    (delivery : Core.Request.Interface (Hom (Space.product (space result) X) SFinite.weightSpace))
    (encode : Hom X (environment context))
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Request.request delivery fun target density =>
    ∀ x, target (encode x) = SFinite.weight (sectionWeight density x) (reference x)

/-- Request a density delivered as a scalar. -/
noncomputable abbrev densityAt (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  densityWith (scalarDelivery encode result) encode reference

/-- Request a density delivered as code. -/
noncomputable abbrev densityCodeAt (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  densityWith (codeDelivery encode result) encode reference

/-- A density answer's target is the reference reweighted by the answer's
density, at every parameter and through any delivery. -/
@[trust_claim] theorem target_eq
    {delivery : Core.Request.Interface (Hom (Space.product (space result) X) SFinite.weightSpace)}
    {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer
      (densityWith delivery encode reference) program) (x : X.Carrier) :
    answer.target (encode x) =
      SFinite.weight (sectionWeight answer.witness x) (reference x) :=
  answer.satisfaction x

/-- A density answer against one reference answers against any pointwise equal
reference law. -/
@[macro_inline, trust_claim] def congrRef
    {delivery : Core.Request.Interface (Hom (Space.product (space result) X) SFinite.weightSpace)}
    {encode : Hom X (environment context)}
    {reference other : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (same : ∀ x, reference x = other x)
    (answer : Core.Law.LawAnswer (densityWith delivery encode reference) program) :
    Core.Law.LawAnswer (densityWith delivery encode other) program where
  exhibit := answer.exhibit
  holds := ⟨answer.target, answer.witness, answer.denotation,
    fun x => (answer.satisfaction x).trans (congrArg (SFinite.weight _) (same x)),
    answer.realization⟩

/-- A weight over a value and a parameter, read along a map of parameters. -/
noncomputable def reindexWeight (along : Hom Y X)
    (density : Hom (Space.product (space result) X) SFinite.weightSpace) :
    Hom (Space.product (space result) Y) SFinite.weightSpace :=
  Hom.comp density (Space.productMap (Hom.identity (space result)) along)

/-- A reindexed weight's section is the weight's section at the image. -/
@[trust_claim] theorem sectionWeight_reindex (along : Hom Y X)
    (density : Hom (Space.product (space result) X) SFinite.weightSpace) (y : Y.Carrier) :
    sectionWeight (reindexWeight along density) y = sectionWeight density (along y) :=
  Hom.ext fun _ => rfl

/-- A density's equation at a parameter space holds along any map into it. -/
@[trust_claim] theorem reindex_satisfies (along : Hom Y X) {encode : Hom X (environment context)}
    {encode' : Hom Y (environment context)} (same : ∀ y, encode (along y) = encode' y)
    {reference : X.Carrier → SFinite.Law (space result)}
    {target : Core.Law.LawFamily (environment context) (space result)}
    {density : Hom (Space.product (space result) X) SFinite.weightSpace}
    (holds : ∀ x, target (encode x) = SFinite.weight (sectionWeight density x) (reference x))
    (y : Y.Carrier) :
    target (encode' y) =
      SFinite.weight (sectionWeight (reindexWeight along density) y) (reference (along y)) :=
  (congrArg (fun point => target point) (same y)).symm.trans
    ((holds (along y)).trans
      (congrArg (fun weight => SFinite.weight weight (reference (along y)))
        (sectionWeight_reindex along density y).symm))

/-- A scalar density answer at one encoding answers at any encoding that
factors through it, against the reference read along the factor. -/
@[macro_inline, trust_claim] def reindex (along : Hom Y X)
    {encode : Hom X (environment context)} {encode' : Hom Y (environment context)}
    (same : ∀ y, encode (along y) = encode' y)
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer
      (densityAt encode result reference) program) :
    Core.Law.LawAnswer
      (densityAt encode' result fun y => reference (along y)) program where
  exhibit := answer.exhibit
  holds := ⟨answer.target, reindexWeight along answer.witness, answer.denotation,
    reindex_satisfies along same answer.satisfaction,
    fun y value =>
      (congrArg (fun point => ENNReal.finite (answer.exhibit.eval (value, point))) (same y)).symm.trans
        (answer.realization (along y) value)⟩

/-- A code density answer at one encoding answers at any encoding that
factors through it, against the reference read along the factor. -/
@[macro_inline, trust_claim] def codeReindex (along : Hom Y X)
    {encode : Hom X (environment context)} {encode' : Hom Y (environment context)}
    (same : ∀ y, encode (along y) = encode' y)
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer
      (densityCodeAt encode result reference) program) :
    Core.Law.LawAnswer
      (densityCodeAt encode' result fun y => reference (along y)) program where
  exhibit := answer.exhibit
  holds :=
    answer.realization.elim fun safe realized =>
      ⟨answer.target, reindexWeight along answer.witness, answer.denotation,
        reindex_satisfies along same answer.satisfaction, safe, fun y value =>
          (realized (along y) value).elim fun weight held =>
            ⟨weight,
              (congrArg (fun point => Safe.Meaning.meaning answer.exhibit safe (value, point))
                (same y)).symm.trans held.1,
              held.2⟩⟩

/-- A scalar density answer is a code density answer: the code returns the
scalar, so its law is the Dirac law at the scalar's value. A consumer of code
densities serves scalar ones through it. -/
@[macro_inline, trust_claim] def scalarToCode {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (densityAt encode result reference) program) :
    Core.Law.LawAnswer (densityCodeAt encode result reference) program where
  exhibit := .ret answer.exhibit.value
  holds := ⟨answer.target, answer.witness, answer.denotation, answer.satisfaction,
    Safe.ret answer.exhibit.safe, fun x value =>
      ⟨answer.exhibit.eval (value, encode x),
        Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ answer.exhibit.safe _,
        answer.realization x value⟩⟩

/-- A weight over a value and a parameter, read beside a value of a new binder
it ignores. -/
noncomputable def weakenWeight (bound : Ty)
    (density : Hom (Space.product (space result) X) SFinite.weightSpace) :
    Hom (Space.product (space result) (Space.product (space bound) X)) SFinite.weightSpace :=
  Hom.comp density
    (Space.pair (Space.first _ _) (Hom.comp (Space.second _ _) (Space.second _ _)))

/-- A density's equation holds beneath a binder the target ignores, with the
binder's value among the parameters. -/
@[trust_claim] theorem weaken_satisfies (bound : Ty) {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)}
    {target : Core.Law.LawFamily (environment context) (space result)}
    {density : Hom (Space.product (space result) X) SFinite.weightSpace}
    (holds : ∀ x, target (encode x) = SFinite.weight (sectionWeight density x) (reference x))
    (point : (Space.product (space bound) X).Carrier) :
    Hom.comp target (Space.second (space bound) (environment context))
        (Space.productMap (Hom.identity (space bound)) encode point) =
      SFinite.weight (sectionWeight (weakenWeight bound density) point) (reference point.2) :=
  holds point.2

/-- The lifted weakening reads a value beside an ignored binder's value as the
value beside the environment. -/
theorem lookup_liftWeaken (bound : Ty) (value : (space result).Carrier)
    (head : (space bound).Carrier) (image : (environment context).Carrier)
    {ty : Ty} (boundVar : Var (result :: context) ty) :
    lookup (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound) boundVar)
        ((value, (head, image)) : (environment (result :: bound :: context)).Carrier) =
      lookup boundVar ((value, image) : (environment (result :: context)).Carrier) := by
  cases boundVar <;> rfl

/-- WEAKENING. A scalar density answer for a program answers for the program
beneath a binder it does not read, at the encoding extended by the binder's
value, against the reference read at the parameter. It holds at any encoding.
-/
@[macro_inline, trust_claim] def weaken (bound : Ty) {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (densityAt encode result reference) program) :
    Core.Law.LawAnswer
      (densityAt (Space.productMap (Hom.identity (space bound)) encode) result
        fun point : (Space.product (space bound) X).Carrier => reference point.2)
      (program.weaken bound) where
  exhibit :=
    ⟨answer.exhibit.value.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound)),
      (answer.exhibit.value.admitted_rename _).trans answer.exhibit.executable⟩
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff _ _).mp answer.denotation
    refine ⟨Hom.comp answer.target (Space.second _ _), weakenWeight bound answer.witness, ?_,
      weaken_satisfies bound answer.satisfaction, fun point value => ?_⟩
    · refine ⟨Safe.rename _ _ safe, Hom.ext fun input => ?_⟩
      rw [denotes]
      exact congrArg _ (Safe.Meaning.weaken program safe _ input.1 input.2).symm
    · refine Eq.trans ?_ (answer.realization point.2 value)
      exact congrArg ENNReal.finite
        (Safe.Meaning.rename_at answer.exhibit.value answer.exhibit.safe _ _ _ _
          (lookup_liftWeaken bound value point.1 (encode point.2)))

/-- WEAKENING. A code density answer for a program answers for the program
beneath a binder it does not read, at the encoding extended by the binder's
value, against the reference read at the parameter. Its code is the answer's
read beneath the binder. It holds at any encoding. -/
@[macro_inline, trust_claim] def codeWeaken (bound : Ty) {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (densityCodeAt encode result reference) program) :
    Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space bound)) encode) result
        fun point : (Space.product (space bound) X).Carrier => reference point.2)
      (program.weaken bound) where
  exhibit :=
    answer.exhibit.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound))
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff _ _).mp answer.denotation
    obtain ⟨codeSafe, realized⟩ := answer.realization
    refine ⟨Hom.comp answer.target (Space.second _ _), weakenWeight bound answer.witness, ?_,
      weaken_satisfies bound answer.satisfaction, Safe.rename _ _ codeSafe, fun point value => ?_⟩
    · refine ⟨Safe.rename _ _ safe, Hom.ext fun input => ?_⟩
      rw [denotes]
      exact congrArg _ (Safe.Meaning.weaken program safe _ input.1 input.2).symm
    · obtain ⟨weight, law, finite⟩ := realized point.2 value
      exact ⟨weight,
        (Safe.Meaning.rename_at answer.exhibit codeSafe _ _ _ _
          (lookup_liftWeaken bound value point.1 (encode point.2))).trans law, finite⟩

request_facts {
  key := ``densityAt
  category := some .exact }

request_facts {
  key := ``densityCodeAt
  category := some .exact }

request_reading {
  key := ``densityAt
  answer := ``densityAt
  constant := ``densityAt
  programs := #[`program]
  explanation := "Pure nonnegative scalar density code reweighting the stated reference law to the target measure at every parameter."
  reading := {
    noun := "a scalar density of `{program}`"
    run := "it computes a finite nonnegative density at each point without drawing"
    returns := "a finite number `d ≥ 0` at each point `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. Reweighting the stated reference law by `{answer}` recovers \
      ⟦`{program}` θ⟧ exactly at every θ." } }

request_reading {
  key := ``densityCodeAt
  answer := `RePPL.Inference.Density.Parameters.DensityAnswer
  constant := ``densityCodeAt
  programs := #[`program]
  explanation := "Deterministic probability density code reweighting the stated reference law to the target measure at every parameter."
  reading := {
    noun := "a density of `{program}`"
    run := "it computes a finite nonnegative density at each point"
    returns := "a finite number `d ≥ 0` at each point `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. Reweighting the stated reference law by `{answer}` recovers \
      ⟦`{program}` θ⟧ exactly at every θ." } }

/-- The s-finite quasi-Borel law of a first-order carrier measure with its
s-finiteness witness. -/
noncomputable abbrev measureLaw {ty : Ty} (result : Syntax.FirstOrder ty)
    (data : Ch.Carrier.Stock.Discrete.MeasureData result.space) :
    SFinite.Law (space ty) :=
  FirstOrder.Values.ofMeasure result data.measure data.finite

/-- The stock reference law for any first-order type with a stock reference. -/
noncomputable abbrev stockLaw {ty : Ty}
    (supported : (Ch.Carrier.Stock.infer ty).isSome = true) :
    SFinite.Law (space ty) :=
  FirstOrder.Values.ofMeasure ((Ch.Carrier.Stock.infer ty).get supported).result
    ((Ch.Carrier.Stock.infer ty).get supported).stock.measure
    ((Ch.Carrier.Stock.infer ty).get supported).stock.finite

/-- Lebesgue reference law on the real line `ℝ`. -/
noncomputable abbrev lebesgueLaw : SFinite.Law (space (.real .all)) :=
  FirstOrder.Values.ofMeasure (.real .all)
    (Probability.Measure.Real.volume.comap (Ch.Carrier.Stock.Real.refinedInclusion .all))
    (Probability.Measure.Real.volumeSFinite.comap (Ch.Carrier.Stock.Real.refinedInclusion .all))

/-- The reference law induced by a safe program's own embedded quasi-Borel law
at every encoded environment. -/
noncomputable abbrev programLaw (encode : Hom X (environment context)) {grade : Grade}
    (program : Code context grade result) (safe : Safe program Measure.Set.univ) :
    X.Carrier → SFinite.Law (space result) :=
  fun x => Space.Monad.Laws.embed grade (space result)
    (Safe.Meaning.meaning program safe (encode x))

/-- Every safe program has constant density `1` against its own law at every
encoding, with no first-order context or result premise. -/
@[api rules, algorithm Core.Rules.Rank.exactOwnLaw, macro_inline, trust_claim] def sameAt
    {encode : Hom X (environment context)} {grade : Grade}
    {program : Code context grade result}
    (safe : Safe program Measure.Set.univ := by assumption) :
    Core.Law.LawAnswer (densityAt encode result (programLaw encode program safe)) program where
  exhibit := ⟨.rat .nonneg ⟨1, rfl⟩, rfl⟩
  holds := by
    refine ⟨_, Hom.constant (Space.product (space result) X) SFinite.weightSpace ENNReal.one,
      Core.Law.lawDenotation program safe, fun x => ?_, fun x value => ?_⟩
    · have sec : sectionWeight
          (Hom.constant (Space.product (space result) X) SFinite.weightSpace ENNReal.one) x =
          Hom.constant (space result) SFinite.weightSpace ENNReal.one :=
        Hom.ext fun _ => rfl
      rw [sec, SFinite.weight_one]
      rfl
    · exact congrArg ENNReal.finite
        ((Safe.Rules.literal_apply (context := result :: context) (.real .nonneg) ⟨1, rfl⟩ _
            (value, encode x)).trans
          Probability.Real.NNReal.ofRat_one)

/-- Code density rule (`Density p (law p)`): every safe program has constant
density code `pure 1` against its own law at any encoding, without first-order
premises. -/
@[api rules, algorithm Core.Rules.Rank.exactOwnLaw, trust_claim] def sameCodeAt
    {encode : Hom X (environment context)} {grade : Grade}
    {program : Code context grade result}
    (safe : Safe program Measure.Set.univ := by assumption) :
    Core.Law.LawAnswer (densityCodeAt encode result (programLaw encode program safe)) program :=
  scalarToCode (sameAt safe)

/-- Lifting a probability program to the s-finite measure grade keeps its scalar
density against any reference law. -/
@[macro_inline, trust_claim] def liftAt {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)}
    {program : Code context .prob result}
    (answer : Core.Law.LawAnswer (densityAt encode result reference) program) :
    Core.Law.LawAnswer (densityAt encode result reference) program.lift where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    refine ⟨_, answer.witness, Core.Law.lawDenotation program.lift (Safe.lift safe), fun x => ?_,
      answer.realization⟩
    have liftEq : Safe.Meaning.meaning program.lift (Safe.lift safe) (encode x) =
        SFinite.ofProbability (Safe.Meaning.meaning program safe (encode x)) :=
      (Safe.Meaning.meaning_apply _ _ _).trans
        ((Safe.lift_apply program (Safe.lift safe) ⟨encode x, trivial⟩).trans
          (congrArg _ (Safe.Meaning.meaning_apply _ _ _).symm))
    have eq := answer.satisfaction x
    rw [denotes] at eq
    exact liftEq.trans eq

/-- Lifting a probability program to the s-finite measure grade keeps its code
density against any reference law. -/
@[api rules, algorithm Core.Rules.Rank.exactComputed, trust_claim] def liftCodeAt
    {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)}
    {program : Code context .prob result}
    (answer : Core.Law.LawAnswer (densityCodeAt encode result reference) program) :
    Core.Law.LawAnswer (densityCodeAt encode result reference) program.lift where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    refine ⟨_, answer.witness, Core.Law.lawDenotation program.lift (Safe.lift safe), fun x => ?_,
      answer.realization⟩
    have liftEq : Safe.Meaning.meaning program.lift (Safe.lift safe) (encode x) =
        SFinite.ofProbability (Safe.Meaning.meaning program safe (encode x)) :=
      (Safe.Meaning.meaning_apply _ _ _).trans
        ((Safe.lift_apply program (Safe.lift safe) ⟨encode x, trivial⟩).trans
          (congrArg _ (Safe.Meaning.meaning_apply _ _ _).symm))
    have eq := answer.satisfaction x
    rw [denotes] at eq
    exact liftEq.trans eq

end RePPL.Inference.Density.Law

namespace RePPL.Inference.Density.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Exact.Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

/-- Law-level `Answer` alias behind `Density program reference` on general
(including higher-order) contexts. -/
abbrev DensityAnswer (program : Code context grade ty)
    (reference : X.Carrier → SFinite.Law (space ty)) (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer (Law.densityCodeAt encoding.encode ty reference) program

end RePPL.Inference.Density.Parameters

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
