module

public import RePPL.Api
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.Exact.Church
public import RePPL.Inference.Exact.Stock
public import RePPL.Inference.Core.Law
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import Probability.Measure.Kernel.Precomp
public import Probability.Inference.Weighting
meta import Trust.Claim

@[expose] public section

/-! Checked constructions for continuous requests.

Each plan exposes its remaining work as an ordinary Lean type. Its first
premise is safety in every environment, `HigherOrder.Safe program Set.univ`. Its later
analytic and delivery premises read that law through its first-order kernel.

The safety is a proof, so compiled code erases it. An answer a plan
reconstructs is computable whenever its exhibit is, and `derive` makes plain
`def`s. The answer builders are `macro_inline` for the same reason: their
kernels and certificates are data arguments only the proof reads.

Delivery is Church code. A sampling answer exhibits a program whose
law is the requested one, a density answer exhibits a pure value
whose free head variable is the point, and an expectation answer exhibits a
pure scalar value. A caller wanting a Lean function instead uses the
`semanticValue` interfaces in RePPL/Inference/Exact/Requests.lean.

An answer's subject is the source's law, `churchLawSubject`, and its request
reads that law through `familyView`: the first-order kernel at the encoded
parameters. The source's denotation supplies its law, and familyView_meaning
identifies that view with the source's first-order kernel.

Nothing here claims that a delivered program runs. Lowering, numerical, and
native evidence stay separate.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Plan

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space
open Exact.Requests

variable {α : Type} {source : Space α}

/-- A pure, measurable Church value. It is the exhibit of every scalar and
density delivery here: a density reads the point from the head of its context,
and a scalar reads only the encoded parameters. -/
structure ChurchValue {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) : Type where
  value : context ⊢ ty
  evidence : ValueEvidence environment result value

/-- The meaning of a delivered value at one environment. -/
noncomputable def ChurchValue.eval {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (delivered : ChurchValue environment result) (input : Env base context) : ty.denote base :=
  delivered.value.eval base delivered.evidence.pure input

/-- A program that denotes a requested kernel, with the interpretation proving
it. A program that already denotes its own target delivers itself through
`Deliverable.self`; a tool that rewrites a program produces one of these. -/
structure Deliverable {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade)
    (target : Kernel environment.space result.space) : Type where
  program : Code context grade ty
  law : ∃ interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program,
    interpretation.kernel = target

/-- A program is a delivery of its own meaning. The interpretation only proves
the law, so it never reaches compiled code. -/
@[macro_inline, trust_claim] def Deliverable.self {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    Deliverable environment result grade interpretation.kernel :=
  ⟨program, interpretation, rfl⟩

/-- Every kernel interpretation of a delivered program denotes the target. -/
@[trust_claim] theorem Deliverable.law_apply {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {target : Kernel environment.space result.space}
    (deliverable : Deliverable environment result grade target)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      deliverable.program) : interpretation.kernel = target := by
  obtain ⟨_, law⟩ := deliverable.law
  exact law

/-- A delivery of one kernel delivers any kernel equal to it. -/
@[trust_claim] def Deliverable.transport {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {target other : Kernel environment.space result.space}
    (deliverable : Deliverable environment result grade target) (same : target = other) :
    Deliverable environment result grade other :=
  ⟨deliverable.program, same ▸ deliverable.law⟩

/-- A program whose law agrees with a requested kernel at every point a
request encodes. A sampling request reads its law only there, so a program that
agrees with the source on a domain holding every encoded point delivers it. -/
@[trust_claim] structure DeliverableAt {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) {source : Space α}
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (target : Kernel environment.space result.space) : Type where
  program : Code context grade ty
  law : ∃ interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program,
    interpretation.kernel.precomp encode measurable = target.precomp encode measurable

/-- Every kernel interpretation of a program delivered at the request's points
denotes the target there. -/
@[trust_claim] theorem DeliverableAt.law_apply {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty} {source : Space α}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {target : Kernel environment.space result.space}
    (deliverable : DeliverableAt environment result grade encode measurable target)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      deliverable.program) :
    interpretation.kernel.precomp encode measurable = target.precomp encode measurable := by
  obtain ⟨_, law⟩ := deliverable.law
  exact law

/-- A program that denotes the kernel everywhere denotes it at the request's
points. -/
@[macro_inline, trust_claim] def Deliverable.restrict {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {target : Kernel environment.space result.space}
    (deliverable : Deliverable environment result grade target) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    DeliverableAt environment result grade encode measurable target :=
  ⟨deliverable.program,
    deliverable.law.imp fun _ law =>
      congrArg (fun kernel => Kernel.precomp kernel encode measurable) law⟩

/-- A delivery of one kernel at the request's points delivers any kernel equal
to it. -/
@[macro_inline, trust_claim] def DeliverableAt.transport {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {target other : Kernel environment.space result.space}
    (deliverable : DeliverableAt environment result grade encode measurable target)
    (same : target = other) : DeliverableAt environment result grade encode measurable other :=
  ⟨deliverable.program, same ▸ deliverable.law⟩

/-- A rewrite between first-order law readings that holds on a domain carries a
delivery across it when the domain holds every point the request encodes. The
delivered program is the right side's, and the readings only prove the law. -/
@[macro_inline, trust_claim] def DeliverableAt.ofRewrite {context : Ctx} {ty : Ty}
    {grade sourceGrade targetGrade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {code : Code context sourceGrade ty} {code' : Code context targetGrade ty}
    {domain : Env base context → Prop}
    (sourceMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result code)
    (targetMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result code')
    (same : ∀ input, domain input → sourceMeaning.kernel input = targetMeaning.kernel input)
    (within : ∀ parameter, domain (encode parameter))
    (delivery : DeliverableAt environment result grade encode measurable targetMeaning.kernel) :
    DeliverableAt environment result grade encode measurable sourceMeaning.kernel :=
  ⟨delivery.program, delivery.law.imp fun _ law =>
    law.trans (Kernel.ext fun parameter => by
      rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact (same (encode parameter) (within parameter)).symm)⟩

/-- A derivative of one kernel is a derivative of any kernel equal to it, with
the same density. The density the later premises read remains the
certificate's own. -/
@[trust_claim] def transportDerivative {β : Type} {target : Space β}
    {kernel other reference : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (same : kernel = other) :
    Kernel.RadonNikodymDerivative other reference where
  density := derivative.density
  density_measurable := derivative.density_measurable
  reconstruct := same ▸ derivative.reconstruct

/-- A derivative against one reference is a derivative against any reference
equal to it, with the same density. A certificate can therefore move
at either its source or its reference kernel. -/
@[trust_claim] def transportReference {β : Type} {target : Space β}
    {kernel reference other : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (same : reference = other) :
    Kernel.RadonNikodymDerivative kernel other where
  density := derivative.density
  density_measurable := derivative.density_measurable
  reconstruct := same ▸ derivative.reconstruct

/-- Request exact sampling from a target kernel. A witness is a kernel
that equals the target, and the target must have total mass one at every input.
The caller's `delivery` interface specifies how an exhibit realizes that
kernel. In particular, choosing a λCh interface requires program syntax and
its semantic certificate. A budgeted attempt with possible exhaustion has a
separate contract in `Requests.Attempt`. -/
@[implicit_reducible, trust_claim] def sampleRequest {β : Type} {result : Space β}
    (delivery : Core.Request.Interface (Kernel source result)) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun target witness =>
    witness = target ∧ ∀ input, Measure.IsProbability (target input)

request_facts {
  key := ``sampleRequest
  category := some .exactSampler
  plan? := some `RePPL.Inference.Exact.Plan.samplePlan }

/-! ### Weighted sampling evidence -/

/-- At every input, the kernel `weighted` is a probability distribution
of a value `X` and a finite nonnegative weight `W`, properly weighted for the
target measure. Proper weighting means that reweighting each draw by `W` and
forgetting the weight recovers `target input`. Equivalently, the expectation
of `W * f(X)` equals the target integral of `f` for every nonnegative
measurable test function, with infinite integrals allowed.
`ProperlyWeighted` states the probability and reweighting conditions in
`Probability.Inference`. The equivalent quasi-Borel population contract at
population size one is `SFinite.ProperlyWeightedLaw`, connected by
`Weighted.Law.weightedSampleLaw_iff_properlyWeightedLaw`. -/
@[trust_claim] def WeightedSampleLaw {β : Type} {result : Space β} (target : Kernel source result)
    (weighted : Kernel source (Space.product result nonnegativeBorel)) : Prop :=
  ∀ input, ProperlyWeighted (target input) (weighted input)

/-- Density delivery as a pure Church value whose head variable is the point.
Reading a delivered weight forces it finite, which is what a nonnegative Church
carrier already is. -/
@[implicit_reducible, trust_claim] def churchDensityFamily {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (point : FirstOrder ty)
    (encode : α → Env base context) : Core.Request.Interface (α → ty.denote base → ENNReal) where
  Exhibit := ChurchValue (FirstOrderContext.cons point environment) (.real .nonneg)
  realizes delivered density :=
    ∀ parameter value,
      ENNReal.finite (delivered.eval (value, encode parameter)) = density parameter value

/-- Nonnegative scalar delivery as a pure Church value over the parameters. -/
@[implicit_reducible, trust_claim] def churchScalarFamily {context : Ctx}
    (environment : FirstOrderContext context) (encode : α → Env base context) :
    Core.Request.Interface (α → ENNReal) where
  Exhibit := ChurchValue environment (.real .nonneg)
  realizes delivered value :=
    ∀ parameter, ENNReal.finite (delivered.eval (encode parameter)) = value parameter

/-- Signed scalar delivery as a pure Church value over the parameters. -/
@[implicit_reducible, trust_claim] def churchRealScalarFamily {context : Ctx}
    (environment : FirstOrderContext context) (encode : α → Env base context) :
    Core.Request.Interface (α → Carrier) where
  Exhibit := ChurchValue environment (.real .all)
  realizes delivered value := ∀ parameter, (delivered.eval (encode parameter)).val = value parameter

section Plans

variable {context : Ctx} {ty : Ty}

/-- A source law read as a kernel family: its first-order kernel at the
encoded parameters. Continuous requests ask about a law through this view. -/
@[trust_claim] noncomputable def familyView (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Core.Law.LawFamily (Meaning.Space.Types.environment context) (Meaning.Space.Types.space ty) →
      Kernel source result.space :=
  fun law =>
    (Meaning.FirstOrder.Values.firstOrderKernel environment result law).precomp encode measurable

/-- A law answer holds of its own viewed target: its witness satisfies the
request there, and its exhibit realizes it. No interpretation is chosen. -/
@[trust_claim] theorem law_holds_target {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Core.Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (request.pullback (familyView source environment result encode measurable)) program) :
    ∃ witness,
      Core.Request.Sat request
          (familyView source environment result encode measurable answer.target) witness ∧
        Core.Request.Realizes (Core.Request.Iface request) answer.exhibit witness :=
  ⟨answer.witness, (Core.Request.pullback_sat _ _ _ _).mp answer.satisfaction, answer.realization⟩

/-- The view of a program's own law is its first-order kernel at the encoded
parameters. -/
@[trust_claim] theorem familyView_meaning {grade : Grade} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {program : Code context grade ty}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    familyView source environment result encode measurable
        (Probability.QuasiBorel.Hom.comp
          (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
          (Meaning.Safe.Meaning.meaning program meaning.safe)) =
      meaning.kernel.precomp encode measurable := by
  unfold Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel
  rfl

/-- A law answer holds of its source's first-order kernel: the answer's own
denotation says the source is safe everywhere, and its witness satisfies the
request at that kernel. -/
@[trust_claim] theorem law_view {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Core.Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (request.pullback (familyView source environment result encode measurable)) program) :
    ∃ (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
      (witness : _),
      Core.Request.Sat request (meaning.kernel.precomp encode measurable) witness ∧
        Core.Request.Realizes (Core.Request.Iface request) answer.exhibit witness := by
  obtain ⟨safe, equal⟩ :=
    (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
  obtain ⟨witness, satisfied, realized⟩ := law_holds_target answer
  rw [equal,
    familyView_meaning _ _ _ _ _
      (⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
        program)] at satisfied
  exact ⟨⟨safe⟩, witness, satisfied, realized⟩

/-- A law answer's source is safe everywhere: its denotation says so. -/
@[trust_claim] theorem law_meaning {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Core.Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (request.pullback (familyView source environment result encode measurable)) program) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program :=
  (law_view answer).elim fun meaning _ => meaning

/-- A law answer's viewed target is the source's kernel at the encoded
parameters, at every first-order reading of the source. -/
@[trust_claim] theorem law_target_reading {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Core.Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (request.pullback (familyView source environment result encode measurable)) program)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    familyView source environment result encode measurable answer.target =
      meaning.kernel.precomp encode measurable := by
  obtain ⟨safe, equal⟩ :=
    (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
  rw [equal]
  exact familyView_meaning source environment result encode measurable meaning

/-- A law answer's viewed target is the source's kernel at the encoded input,
at every first-order reading of the source. -/
@[trust_claim] theorem law_target_reading_apply {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {request : Core.Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Core.Law.LawAnswer
      (request.pullback (familyView source environment result encode measurable)) program)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (input : α) :
    familyView source environment result encode measurable answer.target input =
      meaning.kernel (encode input) := by
  rw [law_target_reading answer meaning, Kernel.precomp_apply]

/-- A law answer's claim follows from its request at the source's first-order
kernel. -/
@[trust_claim] theorem law_view_of {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Core.Request (Kernel source result.space)} {program : Code context grade ty}
    {exhibit : Core.Request.RequestExh request}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (holds : ∃ witness,
      Core.Request.Sat request (meaning.kernel.precomp encode measurable) witness ∧
        Core.Request.Realizes (Core.Request.Iface request) exhibit witness) :
    ∃ law witness,
      Core.Answer.Sem (Core.Law.churchLawSubject context grade ty) program law ∧
        Core.Request.Sat (request.pullback (familyView source environment result encode measurable))
          law witness ∧
        Core.Request.Realizes (Core.Request.Iface request) exhibit witness := by
  apply (Core.Agreement.Answers.pullback_iff _ (Core.Law.lawDenotation program meaning.safe)).mpr
  rw [familyView_meaning _ _ _ _ _ meaning]
  exact holds

/-- An exact sampler for a probability program, delivered as λCh code.
`encode` maps each parameter in measurable space `source` into the program's
environment, and `measurable` certifies that map. `environment` and `result`
provide first-order measurable interpretations of the context and output.
A completed answer retains the source `program`, proves its denotation, and
supplies probability code whose kernel equals the source kernel at every
encoded parameter. The guarantee concerns the program's mathematical law. -/
abbrev ChurchSampleAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (program : context ⊢ Prob ty) :=
  Core.Law.LawAnswer
    ((sampleRequest
        (Church.churchFamily source environment result .prob encode measurable)).pullback
      (familyView source environment result encode measurable))
    program

/-- A density against a stated reference, delivered as Church code. -/
abbrev ChurchDensityAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (grade : Grade)
    (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference) :=
  Core.Law.LawAnswer
    ((densityRequest (churchDensityFamily environment result encode) reference).pullback
      (familyView source environment result encode measurable))
    program

/-- A nonnegative expectation, delivered as Church code. -/
abbrev ChurchIntegralAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (grade : Grade)
    (program : Code context grade ty) (integrand : ty.denote base → ENNReal) :=
  Core.Law.LawAnswer
    ((integralRequest (churchScalarFamily environment encode) integrand).pullback
      (familyView source environment result encode measurable))
    program

/-- Answer the total-mass request for a single score by returning its
weight. `weight` is pure λCh value syntax for a finite nonnegative number,
together with its first-order interpretation. The source `.score weight.value`
has the unit value as its only result, with mass equal to that weight.
At every parameter encoded by `encode`, the delivered scalar therefore equals
the integral of one under the score's measure. The implicit arguments supply the measurable parameter
encoding and environment interpretation. Zero weight is permitted. -/
def scoreMass {α : Type} {source : Space α} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (weight : ChurchValue environment (.real .nonneg)) :
    ChurchIntegralAnswer source environment .unit encode measurable .sfin (.score weight.value)
      (fun _ => ENNReal.one) where
  exhibit := weight
  holds := by
    let interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .unit
        (.score weight.value) := .score weight.evidence.pure
    apply law_view_of interpretation
    refine ⟨fun parameter =>
        lintegral (interpretation.kernel (encode parameter)) (fun _ => ENNReal.one),
      fun _ => rfl, fun parameter => ?_⟩
    show ENNReal.finite (weight.value.eval base weight.evidence.pure (encode parameter)) =
      lintegral (interpretation.kernel (encode parameter)) (fun _ => ENNReal.one)
    rw [lintegral_const, ENNReal.one_mul,
      Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_score_apply interpretation
        weight.evidence.pure,
      Measure.smul_apply_measurable _ _ (Space.univ _), Measure.dirac_apply _ _ (Space.univ _),
      ite_eq_left (show (Set.univ : Set Unit) () from True.intro), ENNReal.mul_one]

/-- Low-level `Answer` type alias for exact finite signed integrals of a
parameter-dependent real integrand `integrand : α → ty.denote base → Carrier`
against `program`'s measure, delivered as pure signed real λCh scalar code.

Discharges safe first-order denotation of `program`, `HasRealIntegral` at every
encoded parameter (requiring both positive and negative part integrals to be
finite), and exact realization by the delivered pure real λCh scalar.

Takes explicit carrier parameters `source`, `environment`, `result`, `encode`,
and `measurable` (wrapped with inferred encoding by
`Requests.Encoded.ChurchRealIntegralAnswer`), while nonnegative observables are
normally requested via `request ... : Integral p f := derive`. -/
@[api requests]
abbrev ChurchRealIntegralAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (grade : Grade)
    (program : Code context grade ty) (integrand : α → ty.denote base → Carrier) :=
  Core.Law.LawAnswer
    ((realIntegralRequest (churchRealScalarFamily environment encode) integrand).pullback
      (familyView source environment result encode measurable))
    program

/-- The sampling answer a delivery gives. The law is read only at the
request's points. The interpretation only proves the answer, so it never
reaches compiled code. -/
@[macro_inline, trust_claim] def churchSampleAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {program : context ⊢ Prob ty}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (deliverable : DeliverableAt environment result .prob encode measurable interpretation.kernel) :
    ChurchSampleAnswer source environment result encode measurable program where
  exhibit := deliverable.program
  holds := law_view_of interpretation ⟨_, ⟨rfl, fun input => by
        rw [Kernel.precomp_apply]
        exact interpretation.kernel_isProbability (encode input)⟩, deliverable.law⟩

/-- The source's denotation, read through the family view, at its safety. -/
@[trust_claim] theorem familyView_safe {grade : Grade} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (program : Code context grade ty) (safe : Meaning.Safe program Set.univ) :
    ∃ law,
      Core.Answer.Sem (Core.Law.churchLawSubject context grade ty) program law ∧
        familyView source environment result encode measurable law =
          (⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
              program).kernel.precomp
            encode measurable :=
  ⟨_, Core.Law.lawDenotation program safe,
    familyView_meaning source environment result encode measurable ⟨safe⟩⟩

/-- Sampling needs the source to be safe everywhere and a program denoting the
same kernel at the request's points. -/
@[macro_inline, trust_claim] def samplePlan (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) :
    Refinement (ChurchSampleAnswer source environment result encode measurable program) :=
  Refinement.dependent (Meaning.Safe program Set.univ) fun safe =>
    Refinement.dependent
      (DeliverableAt environment result .prob encode measurable
        (⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          program).kernel)
      fun deliverable =>
        Refinement.solved (Core.Answer.ofView
          (familyView source environment result encode measurable)
          (familyView_safe source environment result encode measurable program safe)
          { exhibit := deliverable.program
            holds :=
              ⟨_, _, rfl, ⟨rfl, fun input => by
                  rw [Kernel.precomp_apply]
                  exact (⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
                      result program).kernel_isProbability
                    (encode input)⟩, deliverable.law⟩ })

/-- A density needs the source to be safe everywhere, a derivative against the
stated reference, and a delivery realizing it. -/
@[trust_claim] def densityPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty)
    (delivery : Core.Request.Interface (α → ty.denote base → ENNReal))
    (reference : Kernel source result.space) :
    Refinement (Core.Law.LawAnswer
      ((densityRequest delivery reference).pullback
        (familyView source environment result encode measurable))
      program) :=
  Refinement.dependent (Meaning.Safe program Set.univ) fun safe =>
    Refinement.dependent
      (Kernel.RadonNikodymDerivative
        ((⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
            program).kernel.precomp
          encode measurable)
        reference)
      fun derivative =>
        Refinement.dependent (Core.Request.Realizer delivery derivative.density)
          fun implementation =>
            Refinement.solved (Core.Answer.ofView
              (familyView source environment result encode measurable)
              (familyView_safe source environment result encode measurable program safe)
              (densityAnswer (S := Core.Answer.identitySubject _) rfl derivative implementation))

/-- A nonnegative expectation needs the source to be safe everywhere, the
integral law at every parameter, and a delivered scalar realizing it. -/
@[trust_claim] def integralPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty) (integrand : ty.denote base → ENNReal) :
    Refinement
      (ChurchIntegralAnswer source environment result encode measurable grade program integrand) :=
  Refinement.dependent (Meaning.Safe program Set.univ) fun safe =>
    Refinement.dependent ((value : α → ENNReal) ×' ∀ parameter,
        lintegral ((⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          program).kernel.precomp encode measurable parameter) integrand = value parameter)
      fun law =>
        Refinement.dependent (Core.Request.Realizer (churchScalarFamily environment encode) law.1)
          fun implementation =>
            Refinement.solved (Core.Answer.ofView
              (familyView source environment result encode measurable)
              (familyView_safe source environment result encode measurable program safe)
              (integralAnswer (S := Core.Answer.identitySubject _) rfl law.2 implementation))

/-- A finite signed expectation needs the source to be safe everywhere, a
finite signed integral certificate at every parameter, and a delivered scalar. -/
@[trust_claim] def realIntegralPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty) (integrand : α → ty.denote base → Carrier) :
    Refinement (ChurchRealIntegralAnswer source environment result encode measurable grade program
      integrand) :=
  Refinement.dependent (Meaning.Safe program Set.univ) fun safe =>
    Refinement.dependent ((value : α → Carrier) ×' ∀ parameter,
        HasRealIntegral ((⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          program).kernel.precomp encode measurable parameter) (integrand parameter)
          (value parameter)) fun law =>
            Refinement.dependent
              (Core.Request.Realizer (churchRealScalarFamily environment encode) law.1)
              fun implementation =>
                Refinement.solved (Core.Answer.ofView
                  (familyView source environment result encode measurable)
                  (familyView_safe source environment result encode measurable program safe)
                  (realIntegralAnswer (S := Core.Answer.identitySubject _) rfl law.2
                    implementation))

end Plans

end RePPL.Inference.Exact.Plan
