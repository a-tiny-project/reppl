module

public import RePPL.Api
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
meta import Trust.Claim

@[expose] public section

/-!
# The integral request at the law

`Mass p` and `Integral p observable` ask the law request
`Requests.Law.lawIntegralRequest` at an encoding's parameters
(`Encoded.IntegralAnswer`). The integrand is a function on the result type's
quasi-Borel carrier, so the request names no first-order evidence for the
result. An observable is read at the law by its own meaning
(`Observable.lawIntegrand`).

The refinement is stated at the law as well (`integralPlan`): the source's
safety, the integral of its law at every parameter, and a scalar realizing it.
It asks for the value, so a caller builds it by hand; the request's facts name
no plan for `derive` to apply.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Integral.Law

open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types
open Exact.Law.Continuous.Law (Scalar IntegralAnswer scalarFamily)

variable {X : Core.Law.QSpace} {Γ : Ctx} {g : Grade} {τ : Ty}
  {encode : Hom X (environment Γ)} {p : Code Γ g τ}

/-- An integral answer for one integrand answers every integrand equal to it
at each value, with the same scalar. -/
@[macro_inline, trust_claim] def reintegrand {f f' : (space τ).Carrier → ENNReal}
    (answer : IntegralAnswer encode p f) (same : ∀ value, f value = f' value) :
    IntegralAnswer encode p f' where
  exhibit := answer.exhibit
  holds := by
    obtain rfl : f = f' := funext same
    exact answer.holds

/-- An integral answer at one encoding answers at every encoding whose
environments the first reaches, with the same scalar: the integral and the
scalar are read at the environment, whichever parameter names it. -/
@[macro_inline, trust_claim] def reencode {Y : Core.Law.QSpace}
    {encode' : Hom Y (environment Γ)} {f : (space τ).Carrier → ENNReal}
    (answer : IntegralAnswer encode p f) (covers : ∀ y, ∃ x, encode x = encode' y) :
    IntegralAnswer encode' p f where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := answer.holds
    refine ⟨target, fun y => ENNReal.finite (answer.exhibit.eval (encode' y)), denotes,
      fun y => ?_, fun y => rfl⟩
    obtain ⟨x, same⟩ := covers y
    have integral : Measure.lintegral (target (encode x)).val f =
        ENNReal.finite (answer.exhibit.eval (encode x)) :=
      (satisfied x).trans (realizes x).symm
    rw [same] at integral
    exact integral

/-- A nonnegative expectation at the law needs the source to be safe
everywhere, the integral of its law at every parameter, and a delivered scalar
realizing it. -/
@[trust_claim] def integralPlan (encode : Hom X (environment Γ)) (p : Code Γ g τ)
    (f : (space τ).Carrier → ENNReal) : Refinement (IntegralAnswer encode p f) :=
  Refinement.dependent (Meaning.Safe p Measure.Set.univ) fun safe =>
    Refinement.dependent ((value : X.Carrier → ENNReal) ×' ∀ x,
        Measure.lintegral
          (Space.Monad.Laws.embed g (space τ) (Safe.Meaning.meaning p safe (encode x))).val
          f = value x)
      fun law =>
        Refinement.dependent (Core.Request.Realizer (scalarFamily encode) law.1)
          fun implementation =>
            Refinement.solved (Exact.Law.Continuous.Law.integralAnswer p safe law.2 implementation)

end RePPL.Inference.Exact.Integral.Law

namespace RePPL.Inference.Exact.Encoded

open Probability Probability.Real Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Space
open RePPL.Ch.Meaning.Space.Types (space)

/-- An observable's integrand at the law: the finite value its pure code means
at a result. -/
noncomputable def Observable.lawIntegrand {ty : Ty} (observable : Val [ty] (.real .nonneg))
    (pure : Pure observable := by rfl) (outcome : (space ty).Carrier) : ENNReal :=
  ENNReal.finite
    ((⟨observable, pure⟩ : Exact.Law.Continuous.Law.Scalar [ty]).eval (outcome, ()))

open QuasiBorel Ch.Meaning.Space.Types in
noncomputable def Observable.lawTest {ty : Ty} (observable : Val [ty] (.real .nonneg))
    (pure : Pure observable) : Hom (space ty) SFinite.weightSpace :=
  Hom.comp (Hom.ofMeasurable Measure.Real.finite_measurable)
    (Hom.comp (⟨observable, pure⟩ : Exact.Law.Continuous.Law.Scalar [ty]).eval
      (Space.pair (Hom.identity (space ty)) (Hom.constant (space ty) (environment []) ())))

open QuasiBorel Ch.Meaning.Space.Types in
@[trust_claim] theorem Observable.lawIntegrand_measurable {ty : Ty}
    (observable : Val [ty] (.real .nonneg)) (pure : Pure observable) :
    Measure.ENNRealMeasurable (Space.toMeasurable (space ty)) (lawIntegrand observable pure) :=
  SFinite.weight_measurable (lawTest observable pure)

/-- The class form of an exact nonnegative integral: the law request
`Requests.Law.lawIntegralRequest` at the encoding's parameters, delivered as a
pure finite scalar. The integrand reads the result type's quasi-Borel
carrier, so the type names no first-order evidence for the result. -/
abbrev IntegralAnswer {α : Type} {context : Ctx} {ty : Ty} {grade : Grade}
    (source : Measure.Space α) (environment : FirstOrderContext context)
    (program : Code context grade ty) (integrand : (space ty).Carrier → ENNReal)
    (encoding : Encoding source environment := by infer_encoding) :=
  Exact.Law.Continuous.Law.IntegralAnswer (lawEncoding encoding.measurable) program integrand

/-- Encoded `Answer` type alias behind `Mass program`: specializes
`IntegralAnswer` to the constant integrand `1`, delivering a pure finite
nonnegative λCh scalar whose value equals the unnormalized total mass
`∫ 1 d⟦program θ⟧` at every encoded parameter.

Discharges safe denotation of `program`, finiteness of the total mass
(including zero mass), and exact realization by pure λCh code without requiring
a first-order witness on the result type `ty`.

Surface users write `request z : Mass program := derive` rather than supplying
`source`, `environment`, and `encoding` explicitly. -/
@[api requests]
abbrev MassAnswer {α : Type} {context : Ctx} {ty : Ty} {grade : Grade}
    (source : Measure.Space α) (environment : FirstOrderContext context)
    (program : Code context grade ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  IntegralAnswer source environment program (fun _ => ENNReal.one) encoding

/-- Encoded `Answer` type alias behind `Integral program observable`:
specializes `IntegralAnswer` to the evaluation of a pure nonnegative λCh
observable `observable : Val [ty] (.real .nonneg)`, delivering a pure finite
nonnegative λCh scalar equal to `∫ observable d⟦program θ⟧` at every encoded
parameter.

Discharges safe denotation of `program`, purity of `observable`, finiteness of
the unnormalized integral, and exact realization by pure λCh code (this equals
a posterior expectation only when `program` has total mass one).

Surface users write `request m : Integral program observable := derive` rather
than naming `source`, `environment`, and `encoding` explicitly. -/
@[api requests]
abbrev ObservableIntegralAnswer {α : Type} {context : Ctx} {ty : Ty} {grade : Grade}
    (source : Measure.Space α) (environment : FirstOrderContext context)
    (program : Code context grade ty) (observable : Val [ty] (.real .nonneg))
    (pure : Pure observable := by rfl)
    (encoding : Encoding source environment := by infer_encoding) :=
  IntegralAnswer source environment program (Observable.lawIntegrand observable pure) encoding

end RePPL.Inference.Exact.Encoded

namespace RePPL.Inference.Exact.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

abbrev MassAnswer (program : Code context grade ty) (encoding : LawEncoding X context) :=
  Law.Continuous.Law.IntegralAnswer encoding.encode program (fun _ => Real.ENNReal.one)

abbrev ObservableIntegralAnswer (program : Code context grade ty)
    (observable : Val [ty] (.real .nonneg)) (pure : Pure observable)
    (encoding : LawEncoding X context) :=
  Law.Continuous.Law.IntegralAnswer encoding.encode program
    (Encoded.Observable.lawIntegrand observable pure)

end RePPL.Inference.Exact.Parameters
