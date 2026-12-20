module

public import RePPL.Api
public import RePPL.Inference.Core.Law
public import RePPL.Inference.Exact.Requests
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Build
meta import RePPL.Ch.Meaning.Safe.TacticAttr
public import Probability.QuasiBorel.SFinite.Mass
public import Probability.QuasiBorel.SFinite.Weighting
import RePPL.Inference.Core.RequestMetadata
public import RePPL.Ch.Meaning.Square
public import RePPL.Ch.Meaning.Rewrite
meta import RePPL.Inference.Core.RequestMetadata
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Law

open Probability Probability.QuasiBorel Probability.Real
open Exact.Requests

/-- Request the exact nonnegative integral of `f` under each law in a
family from quasi-Borel space `X` to laws on `Y`. `SFinite.toKernel` reads the
family as a measurable kernel, and `pullback` asks the ordinary
`integralRequest` about that kernel without changing its witnesses or delivery
interface. A witness `value` must equal the integral at every `x : X.Carrier`.
`ENNReal` allows infinity, and the supplied `delivery` determines whether the
representation can realize such a value. -/
@[trust_claim] noncomputable def lawIntegralRequest {X Y : Core.Law.QSpace}
    (delivery : Core.Request.Interface (X.Carrier → ENNReal)) (f : Y.Carrier → ENNReal) :
    Core.Request (Core.Law.LawFamily X Y) :=
  Core.Request.pullback SFinite.toKernel (integralRequest delivery f)

@[trust_claim] theorem lawIntegralRequest_sat {X Y : Core.Law.QSpace}
    (delivery : Core.Request.Interface (X.Carrier → ENNReal)) (f : Y.Carrier → ENNReal)
    (μ : Core.Law.LawFamily X Y) (value : X.Carrier → ENNReal) :
    Core.Request.Sat (lawIntegralRequest delivery f) μ value ↔
      ∀ x, Measure.lintegral (μ x).val f = value x :=
  Iff.rfl

/-- Surface request name for the exact total mass `∫ 1 d⟦p θ⟧` of a λCh
program's unnormalized `Measure` (or normalized `Prob`) law at every parameter,
delivered as a pure finite nonnegative λCh scalar (`answer.exhibit.value`).

An answer discharges safe denotation of `p`, finiteness of the total mass at
every encoded parameter (zero mass is permitted), and exact equality between
the scalar's evaluation and the unnormalized total measure.

Surface syntax: `request z : Mass p := derive` (elaborating to
`Requests.Encoded.MassAnswer`), with executable code extracted via `#deliver z`. -/
@[api requests]
def _root_.RePPL.Inference.Exact.Requests.Mass :
    Core.RequestMetadata.State.Algorithms.Command.RequestName :=
  {}

/-- Surface request name for the exact unnormalized nonnegative integral
`∫ f d⟦p θ⟧` of a pure nonnegative λCh observable `f` against `p`'s law at
every parameter, delivered as a pure finite nonnegative λCh scalar
(`answer.exhibit.value`). This is a posterior expectation only when `p` is
already normalized to total mass one.

An answer discharges safe denotation of `p`, purity of `f`, finiteness of the
integral at every encoded parameter, and exact equality between the delivered
scalar and the Lebesgue integral.

Surface syntax: `request m : Integral p f := derive` (elaborating to
`Requests.Encoded.ObservableIntegralAnswer`), extracted via `#deliver m`. -/
@[api requests]
def _root_.RePPL.Inference.Exact.Requests.Integral :
    Core.RequestMetadata.State.Algorithms.Command.RequestName :=
  {}

request_metadata {
  key := ``lawIntegralRequest
  constant := `RePPL.Inference.Exact.Requests.Mass
  form := { answer := `RePPL.Inference.Exact.Encoded.MassAnswer
            programs := #[`program] }
  construction := .law
  lawAnswer? := some `RePPL.Inference.Exact.Parameters.MassAnswer
  printHeads := #[`RePPL.Inference.Exact.Law.Continuous.Law.IntegralAnswer,
    `RePPL.Inference.Exact.Encoded.IntegralAnswer,
    `RePPL.Inference.Exact.Encoded.MassAnswer]
  explanation := "Exact nonnegative integral of the stated observable; Mass asks for the integral of one at every parameter."
  reading := {
    noun := "the total mass of `{program}`"
    run := "it computes a finite nonnegative number from the parameters, without drawing"
    returns := "a finite number `m ≥ 0`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. `{answer}` computes its total mass ∫ 1 d⟦`{program}` θ⟧ \
      exactly. The measure is taken as the program states it, without normalizing, so the \
      mass can be any finite number, including zero." } }

request_metadata {
  key := ``lawIntegralRequest
  constant := `RePPL.Inference.Exact.Requests.Integral
  form := { answer := `RePPL.Inference.Exact.Encoded.ObservableIntegralAnswer
            programs := #[`program], observable? := some `observable }
  construction := .observableIntegral
  lawAnswer? := some `RePPL.Inference.Exact.Parameters.ObservableIntegralAnswer
  printHeads := #[`RePPL.Inference.Exact.Law.Continuous.Law.IntegralAnswer,
    `RePPL.Inference.Exact.Encoded.IntegralAnswer,
    `RePPL.Inference.Exact.Encoded.ObservableIntegralAnswer]
  explanation := "Exact nonnegative integral of the stated Church observable at every parameter."
  reading := {
    noun := "the integral of `{observable}` against `{program}`"
    run := "it computes a finite nonnegative number from the parameters, without drawing"
    returns := "a finite number `m ≥ 0`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. `{answer}` computes ∫ `{observable}` d⟦`{program}` θ⟧ \
      exactly. The measure is taken as the program states it, without normalizing: the \
      result is an expectation only when ⟦`{program}` θ⟧ has total mass 1." } }

request_facts {
  key := ``lawIntegralRequest
  category := some .exact
  schema? := some .integral }

namespace Continuous.Law

@[trust_claim] theorem integral_one {X Y : Core.Law.QSpace} (μ : Core.Law.LawFamily X Y)
    (x : X.Carrier) :
    Measure.lintegral (μ x).val (fun _ => ENNReal.one) = SFinite.mass Y (μ x) := by
  rw [Measure.lintegral_const, ENNReal.one_mul]
  rfl

/-- A finite nonnegative scalar represented by pure λCh value syntax in
context `Γ`. The `value` field holds that syntax, and `executable` certifies
its purity. The context may retain functions or suspended computations, so
this representation does not require a first-order context. Purity gives the
value a mathematical meaning at every environment through `Scalar.safe`. -/
structure Scalar (Γ : Ch.Syntax.Core.Ctx) where
  value : Ch.Syntax.Core.Val Γ (.real .nonneg)
  executable : Ch.Syntax.Core.Pure value

/-- A scalar's pure value has a safe interpretation at every environment.
`Safe value Set.univ` certifies the semantic conditions for `value` on the
whole environment space. The proof follows from the purity evidence stored
in `v.executable`. This concerns λCh semantics, independently of a native
compiler's treatment of the value. -/
@[safe_rule, trust_claim] theorem Scalar.safe {Γ : Ch.Syntax.Core.Ctx} (v : Scalar Γ) :
    Ch.Meaning.Safe v.value Measure.Set.univ :=
  Ch.Meaning.Safe.of_pure v.executable (region := Measure.Set.univ)

/-- A scalar's value is its global meaning. -/
@[trust_claim] noncomputable def Scalar.eval {Γ : Ch.Syntax.Core.Ctx} (v : Scalar Γ) :
    Hom (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space (.real .nonneg)) :=
  Ch.Meaning.Safe.Meaning.meaning v.value v.safe

/-- Deliver an extended nonnegative-valued function by a finite pure λCh
scalar. `encode` is a quasi-Borel morphism mapping each parameter to a program
environment. An exhibit realizes `witness` exactly when evaluating the scalar
at `encode x`, then embedding its finite value into `ENNReal`, equals
`witness x` for every `x`. Consequently, no exhibit realizes an infinite value
at an encoded parameter. -/
noncomputable def scalarFamily {X : Core.Law.QSpace} {Γ : Ch.Syntax.Core.Ctx}
    (encode : Hom X (Ch.Meaning.Space.Types.environment Γ)) :
    Core.Request.Interface (X.Carrier → ENNReal) where
  Exhibit := Scalar Γ
  realizes exhibit witness := ∀ x, ENNReal.finite (exhibit.eval (encode x)) = witness x

/-- An exact nonnegative integral answer about the source program `p`
at the environments reached by `encode`. The answer delivers a pure λCh
scalar that equals the integral of `f` under the program's law at every
encoded parameter. `encode` is a morphism between quasi-Borel spaces, so the
context and result may use the general higher-order semantics.
The answer retains `p` and proves its denotation, the integral identity, and
the scalar's realization of the witness. Since the scalar is finite, a
completed answer establishes finiteness of these integrals. -/
noncomputable abbrev IntegralAnswer {X : Core.Law.QSpace} {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    (encode : Hom X (Ch.Meaning.Space.Types.environment Γ)) (p : Ch.Syntax.Core.Code Γ g τ)
    (f : (Ch.Meaning.Space.Types.space τ).Carrier → ENNReal) :=
  Core.Law.LawAnswer
    ((lawIntegralRequest (scalarFamily encode) f).pullback (fun μ => Hom.comp μ encode)) p

variable {X : Core.Law.QSpace} {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade}
  {τ : Ch.Syntax.Type.Ty} {encode : Hom X (Ch.Meaning.Space.Types.environment Γ)}
  {p : Ch.Syntax.Core.Code Γ g τ} {f : (Ch.Meaning.Space.Types.space τ).Carrier → ENNReal}

/-- An exact integral of a safe source's global law and a pure finite scalar
produce a source-retaining answer. -/
@[macro_inline, trust_claim] def integralAnswer (p : Ch.Syntax.Core.Code Γ g τ)
    (safe : Ch.Meaning.Safe p Measure.Set.univ) {value : X.Carrier → ENNReal}
    (law : ∀ x,
      Measure.lintegral
          (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
            (Ch.Meaning.Safe.Meaning.meaning p safe (encode x))).val
          f = value x)
    (implementation : Core.Request.Realizer (scalarFamily encode) value) :
    IntegralAnswer encode p f where
  exhibit := implementation.exhibit
  holds := ⟨_, value, Core.Law.lawDenotation p safe, law, implementation.realization⟩

/-- An integral answer's scalar is the integral of its source's global law. -/
@[trust_claim] theorem IntegralAnswer.integral (answer : IntegralAnswer encode p f)
    (safe : Ch.Meaning.Safe p Measure.Set.univ) (x : X.Carrier) :
    ENNReal.finite (answer.exhibit.eval (encode x)) =
      Measure.lintegral
        (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
          (Ch.Meaning.Safe.Meaning.meaning p safe (encode x))).val
        f := by
  have satisfied := answer.satisfaction x
  change Measure.lintegral (answer.target (encode x)).val f = answer.witness x at satisfied
  rw [answer.target_of (Core.Law.lawDenotation p safe)] at satisfied
  exact (answer.realization x).trans satisfied.symm

/-- A completed integral-of-one answer evaluates to the source program's
total mass at every encoded input. `safe` certifies that `p` has a meaning
throughout its environment space, and `x` selects the environment `encode x`.
`Laws.embed` places the program's graded meaning in the common space of
s-finite laws, and `SFinite.mass` takes that law's total measure.
The left side evaluates the delivered pure scalar and embeds its finite
nonnegative value into `ENNReal`. Thus the equality includes zero mass and
also establishes finiteness at the chosen input. -/
@[trust_claim] theorem IntegralAnswer.mass (answer : IntegralAnswer encode p (fun _ => ENNReal.one))
    (safe : Ch.Meaning.Safe p Measure.Set.univ) (x : X.Carrier) :
    ENNReal.finite (answer.exhibit.eval (encode x)) =
      SFinite.mass (Ch.Meaning.Space.Types.space τ)
        (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
          (Ch.Meaning.Safe.Meaning.meaning p safe (encode x))) :=
  (IntegralAnswer.integral answer safe x).trans (integral_one
    (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ))
      (Ch.Meaning.Safe.Meaning.meaning p safe))
    (encode x))

/-- An integral answer read through a pure substitution: at an encoding whose
environments, read through the substitution, are the first encoding's
environments, the substituted program's answer is the substituted scalar. -/
@[macro_inline, trust_claim] def IntegralAnswer.subst {Δ : Ch.Syntax.Core.Ctx} {Y : Core.Law.QSpace}
    {encode' : Hom Y (Ch.Meaning.Space.Types.environment Δ)}
    (substitution : Ch.Syntax.Binding.Substitution Γ Δ)
    (admits : Ch.Syntax.Binding.Substitution.Admits substitution)
    (images : ∀ {ty : Ch.Syntax.Type.Ty} (boundVar : Ch.Syntax.Core.Var Γ ty),
      Ch.Meaning.Safe (substitution boundVar) Measure.Set.univ)
    (along : Y.Carrier → X.Carrier)
    (agreement : ∀ y {ty : Ch.Syntax.Type.Ty} (boundVar : Ch.Syntax.Core.Var Γ ty),
      Ch.Meaning.Safe.Meaning.meaning (substitution boundVar) (images boundVar) (encode' y) =
        Ch.Meaning.Space.Types.lookup boundVar (encode (along y)))
    (answer : IntegralAnswer encode p f) :
    IntegralAnswer encode' (p.subst substitution) f where
  exhibit := ⟨answer.exhibit.value.subst substitution,
    Ch.Syntax.Core.Phrase.admitted_subst _ admits answer.exhibit.executable⟩
  holds := by
    obtain ⟨_, witness, ⟨safe, rfl⟩, satisfied, realized⟩ := answer.holds
    have substituted := Ch.Meaning.Safe.subst p substitution images safe
    refine ⟨_, fun y => witness (along y), Core.Law.lawDenotation _ substituted, fun y => ?_,
      fun y => ?_⟩
    · change Measure.lintegral
          (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
            (Ch.Meaning.Safe.Meaning.meaning (p.subst substitution) substituted (encode' y))).val f = _
      rw [Ch.Meaning.Safe.Meaning.subst_at p safe substitution images substituted (encode' y)
        (encode (along y)) (agreement y)]
      exact satisfied (along y)
    · refine (congrArg ENNReal.finite
        (Ch.Meaning.Safe.Meaning.subst_at answer.exhibit.value answer.exhibit.safe substitution images
          _ (encode' y) (encode (along y)) (agreement y))).trans ?_
      exact realized (along y)

/-- A score's mass is its weight: the weight's scalar answers the integral of
one under the score at any encoding. -/
@[macro_inline, trust_claim] def scoreMassAt (weight : Scalar Γ) :
    IntegralAnswer encode (Ch.Syntax.Core.Phrase.score weight.value) (fun _ => ENNReal.one) :=
  integralAnswer _ (Ch.Meaning.Safe.score weight.safe)
    (value := fun x => ENNReal.finite (weight.eval (encode x)))
    (fun x => by
      refine (integral_one (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed .sfin _)
        (Ch.Meaning.Safe.Meaning.meaning _ (Ch.Meaning.Safe.score weight.safe))) (encode x)).trans ?_
      change SFinite.mass _ (Ch.Meaning.Safe.Meaning.meaning (Ch.Syntax.Core.Phrase.score weight.value)
        (Ch.Meaning.Safe.score weight.safe) (encode x)) = _
      rw [Ch.Meaning.Safe.Rules.score_apply _ _ weight.safe, Ch.Meaning.Space.Primitive.scoreValue_apply,
        SFinite.mass_map, SFinite.mass_score]
      rfl)
    ⟨weight, fun _ => rfl⟩

end Continuous.Law


section LawInterface

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Monad Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types

noncomputable def lawInterfaceAt (context : Ctx) (grade : Grade) (result : Ty) :
    Core.Request.Interface (Core.Law.LawFamily (environment context) (space result)) where
  Exhibit := Code context grade result
  realizes code law :=
    ∃ safe : Safe code Measure.Set.univ,
      law = Hom.comp (Laws.embed grade (space result)) (meaning code safe)

/-- Every answer delivered at a program law interface carries safety of its executable. -/
@[safe_rule, trust_claim] theorem exhibit_safe {X : Type} {subject : Core.Answer.Subject X}
    {source : Core.Answer.Src subject} {context : Ctx} {grade : Grade} {result : Ty}
    {spec : X → Core.Law.LawFamily (environment context) (space result) → Prop}
    (answer : Core.Answer subject (Core.Request.request (lawInterfaceAt context grade result) spec) source) :
    Safe answer.exhibit Measure.Set.univ := by
  obtain ⟨safe, _⟩ := answer.realization
  exact safe

noncomputable abbrev lawInterface (context : Ctx) (result : Ty) :=
  lawInterfaceAt context .prob result

@[macro_inline, trust_claim] def renameAt {source target : Ctx} {grade delivery : Grade}
    {result output : Ty} {program : Code source grade result}
    {original : Core.Law.LawFamily (environment source) (space result) →
      Core.Law.LawFamily (environment source) (space output) → Prop}
    {requested : Core.Law.LawFamily (environment target) (space result) →
      Core.Law.LawFamily (environment target) (space output) → Prop}
    (contextMap : Ch.Syntax.Binding.Renaming source target)
    (answer : Core.Law.LawAnswer
      (Core.Request.request (lawInterfaceAt source delivery output) original) program)
    (preserves : ∀ law witness, original law witness →
      requested (Hom.comp law (Ch.Meaning.Space.Renaming.renameEnvironment contextMap))
        (Hom.comp witness (Ch.Meaning.Space.Renaming.renameEnvironment contextMap))) :
    Core.Law.LawAnswer (Core.Request.request (lawInterfaceAt target delivery output) requested)
      (program.rename contextMap) where
  exhibit := answer.exhibit.rename contextMap
  holds := by
    obtain ⟨_, _, ⟨sourceSafe, rfl⟩, satisfied, ⟨outputSafe, rfl⟩⟩ := answer.holds
    refine ⟨_, _, Core.Law.lawDenotation _ (Safe.rename _ contextMap sourceSafe), ?_,
      Safe.rename _ contextMap outputSafe, rfl⟩
    rw [Safe.Meaning.rename program sourceSafe contextMap,
      Safe.Meaning.rename answer.exhibit outputSafe contextMap]
    exact preserves _ _ satisfied

@[macro_inline] def rewriteExhibit {X : Type} {subject : Core.Answer.Subject X}
    {source : Core.Answer.Src subject} {context : Ctx} {result : Ty}
    {satisfied : X → Core.Law.LawFamily (environment context) (space result) → Prop}
    (answer : Core.Answer subject (Core.Request.request (lawInterface context result) satisfied) source)
    {out : Code context .prob result} (refines : Rewrite.LawRefines answer.exhibit out) :
    Core.Answer subject (Core.Request.request (lawInterface context result) satisfied) source where
  exhibit := out
  holds := by
    obtain ⟨target, law, denotes, satisfies, safe, realization⟩ := answer.holds
    obtain ⟨outSafe, same⟩ := refines.meaning safe
    exact ⟨target, law, denotes, satisfies, outSafe,
      realization.trans (congrArg (Hom.comp (Laws.embed .prob (space result))) same).symm⟩

/-- A kernel law over a head value and an environment, read at one environment
as a morphism of the head value. -/
noncomputable def sectionLaw {context : Ctx} {current result : Ty}
    (kernel : Core.Law.LawFamily (environment (current :: context)) (space result))
    (input : (environment context).Carrier) : Hom (space current) (SFinite.object (space result)) :=
  Hom.comp kernel
    (Space.pair (Hom.identity (space current))
      (Hom.constant (space current) (environment context) input))

end LawInterface

end RePPL.Inference.Exact.Law
