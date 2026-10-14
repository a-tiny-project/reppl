import RePPL.Ag.Continuous.Church
import RePPL.Ag.Continuous.Stock
import RePPL.Ag.Law
import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ch.Semantics.Build
import Problib.Measure.Kernel.Precomp
import Problib.Inference.Weighting
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Checked constructions for continuous requests.

Each plan exposes its remaining work as an ordinary Lean type, as the finite
plans in RePPL/Ag/Finite/Plan.lean do. A plan's first premise is that the
source has an interpretation. The request plans ask `Interpretable program`
and state their later premises, the analytic and delivery obligations, at that
proof's first-order kernel. The other plans ask a `Nonempty` proposition whose
witness `Interpretation.build?` supplies and state theirs at the `chosen`
interpretation. Every interpretation of a program has one kernel, so
`chosen_kernel` moves a premise stated at any interpretation to the chosen one.

The interpretation is a proof, so compiled code erases it. An answer a plan
reconstructs is computable whenever its exhibit is, and `derive` makes plain
`def`s. The answer builders are `macro_inline` for the same reason: their
kernels and certificates are data arguments only the proof reads.

Delivery is Church code. A sampling answer exhibits a program whose
interpretation is the requested law, a density answer exhibits a pure value
whose free head variable is the point, and an expectation answer exhibits a
pure scalar value. A caller wanting a Lean function instead uses the
`semanticValue` interfaces in RePPL/Ag/Continuous.lean.

An answer's subject is the source's law, `churchLawSubject`, and its request
reads that law through `familyView`: the first-order kernel at the encoded
parameters. `lawFamilyDenotation` is the one place an interpretation's kernel
meets the law semantics, so every plan reaches the law through it.

Nothing here claims that a delivered program runs. Lowering, numerical, and
native evidence stay separate.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics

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
  law : ∃ interpretation : Interpretation environment result program, ⟦interpretation⟧ = target

/-- A program is a delivery of its own meaning. The interpretation only proves
the law, so it never reaches compiled code. -/
@[macro_inline, trust_claim] def Deliverable.self {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty}
    (interpretation : Interpretation environment result program) :
    Deliverable environment result grade ⟦interpretation⟧ :=
  ⟨program, interpretation, rfl⟩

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
  law : ∃ interpretation : Interpretation environment result program,
    ⟦interpretation⟧.precomp encode measurable = target.precomp encode measurable

/-- A program that denotes the kernel everywhere denotes it at the request's
points. -/
@[macro_inline, trust_claim] def Deliverable.restrict {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {target : Kernel environment.space result.space}
    (deliverable : Deliverable environment result grade target)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    DeliverableAt environment result grade encode measurable target :=
  ⟨deliverable.program, deliverable.law.imp fun _ law =>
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

/-- A rewrite that holds on a domain carries a delivery across it when the
domain holds every point the request encodes. The delivered program is the
right side's, and the interpretations only prove the law. -/
@[macro_inline, trust_claim] def DeliverableAt.ofRewrite {context : Ctx} {ty : Ty}
    {grade sourceGrade targetGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {code : Code context sourceGrade ty} {code' : Code context targetGrade ty}
    {domain : Env base context → Prop}
    (sourceInterpretation : Interpretation environment result code)
    (targetInterpretation : Interpretation environment result code')
    (same : ∀ input, domain input → ⟦sourceInterpretation⟧ input = ⟦targetInterpretation⟧ input)
    (within : ∀ parameter, domain (encode parameter))
    (delivery : DeliverableAt environment result grade encode measurable ⟦targetInterpretation⟧) :
    DeliverableAt environment result grade encode measurable ⟦sourceInterpretation⟧ :=
  ⟨delivery.program, delivery.law.imp fun _ law => law.trans (Kernel.ext fun parameter => by
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    exact (same (encode parameter) (within parameter)).symm)⟩

/-- The interpretation a `Nonempty` premise names. A plan asks only that an
interpretation exists, so a reflected one never reaches compiled code, and it
states its later premises at this one. -/
@[trust_claim] noncomputable def chosen {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty}
    (interpretations : Nonempty (Interpretation environment result program)) :
    Interpretation environment result program :=
  Classical.choice interpretations

/-- Once a `Nonempty` premise is filled with an interpretation, the chosen
kernel is that interpretation's. `derive` rewrites with this, so a later
premise reads as it would at the interpretation itself. -/
@[trust_claim] theorem chosen_intro {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty}
    (interpretation : Interpretation environment result program) :
    ⟦chosen ⟨interpretation⟩⟧ = ⟦interpretation⟧ :=
  Interpretation.unique _ _

/-- A derivative of one kernel is a derivative of any kernel equal to it, with
the same density. `derive` moves a certificate stated at an interpretation to
the chosen one through this, so the density the later premises read is the
certificate's own. -/
@[trust_claim] def transportDerivative {β : Type} {target : Space β} {kernel other reference : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (same : kernel = other) :
    Kernel.RadonNikodymDerivative other reference where
  density := derivative.density
  density_measurable := derivative.density_measurable
  reconstruct := same ▸ derivative.reconstruct

/-- A derivative against one reference is a derivative against any reference
equal to it, with the same density. The importance plan's proposal is chosen
too, so its certificate moves at both kernels. -/
@[trust_claim] def transportReference {β : Type} {target : Space β} {kernel reference other : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (same : reference = other) :
    Kernel.RadonNikodymDerivative kernel other where
  density := derivative.density
  density_measurable := derivative.density_measurable
  reconstruct := same ▸ derivative.reconstruct

/-- The chosen interpretation's kernel is the kernel of any interpretation of
the same program. This moves a caller's premise to the chosen one. -/
@[trust_claim] theorem chosen_kernel {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty}
    (interpretations : Nonempty (Interpretation environment result program))
    (interpretation : Interpretation environment result program) :
    ⟦chosen interpretations⟧ = ⟦interpretation⟧ :=
  Interpretation.unique _ _

/-- Sampling asks for the law itself, with a program denoting it. Exhaustion
does not appear: a budgeted attempt is internal delivery evidence and keeps its
own contract in RePPL/Ag/Continuous/Attempt.lean. -/
@[implicit_reducible, trust_claim] def sampleRequest {β : Type} {result : Space β} (delivery : Interface (Kernel source result)) :
    Request (Kernel source result) :=
  request delivery fun target witness =>
    witness = target ∧ ∀ input, Measure.IsProbability (target input)

/-! ### Weighted sampling evidence -/

/-- The kernel form of the properly weighted equation: at every input, the
delivered law of weighted draws is properly weighted for the target. The draw is
a probability, so a caller can run it, and reweighting it by its weights and
forgetting them recovers the target. The weight space and `ProperlyWeighted`
live in `Problib.Inference`. -/
@[trust_claim] def WeightedSampleLaw {β : Type} {result : Space β} (target : Kernel source result)
    (weighted : Kernel source (Space.product result weightSpace)) : Prop :=
  ∀ input, ProperlyWeighted (target input) (weighted input)

/-- Density delivery as a pure Church value whose head variable is the point.
Reading a delivered weight forces it finite, which is what a nonnegative Church
carrier already is. -/
@[implicit_reducible, trust_claim] def churchDensityFamily {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (point : FirstOrder ty)
    (encode : α → Env base context) : Interface (α → ty.denote base → ENNReal) where
  Exhibit := ChurchValue (FirstOrderContext.cons point environment) .nnreal
  realizes delivered density := ∀ parameter value,
    ENNReal.finite (delivered.eval (value, encode parameter)) = density parameter value

/-- Nonnegative scalar delivery as a pure Church value over the parameters. -/
@[implicit_reducible, trust_claim] def churchScalarFamily {context : Ctx} (environment : FirstOrderContext context) (encode : α → Env base context) :
    Interface (α → ENNReal) where
  Exhibit := ChurchValue environment .nnreal
  realizes delivered value := ∀ parameter,
    ENNReal.finite (delivered.eval (encode parameter)) = value parameter

/-- Signed scalar delivery as a pure Church value over the parameters. -/
@[implicit_reducible, trust_claim] def churchRealScalarFamily {context : Ctx} (environment : FirstOrderContext context) (encode : α → Env base context) :
    Interface (α → Carrier) where
  Exhibit := ChurchValue environment .real
  realizes delivered value := ∀ parameter, delivered.eval (encode parameter) = value parameter

section Plans

variable {context : Ctx} {ty : Ty}

/-- A source law read as a kernel family: its first-order kernel at the
encoded parameters. Continuous requests ask about a law through this view. -/
@[trust_claim] noncomputable def familyView (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    LawFamily (HigherOrder.environment context) (HigherOrder.space ty) →
      Kernel source result.space :=
  fun law => (HigherOrder.firstOrderKernel environment result law).precomp encode measurable

/-- Every interpretation of a source reads its law: the source denotes a law
whose view is the interpretation's kernel at the encoded parameters. -/
@[trust_claim] theorem lawFamilyDenotation {grade : Grade} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {program : Code context grade ty}
    (interpretation : Interpretation environment result program) :
    ∃ law, Sem (churchLawSubject context grade ty) program law ∧
      familyView source environment result encode measurable law =
        ⟦interpretation⟧.precomp encode measurable := by
  obtain ⟨interpretable, kernel⟩ := HigherOrder.interpret_firstOrderKernel interpretation
  exact ⟨_, lawDenotation program interpretable,
    congrArg (fun kernel => Kernel.precomp kernel encode measurable) kernel⟩

/-- A source's law meaning, viewed at the encoded parameters, is the source
kernel there, under every interpretation of the source. -/
@[trust_claim] theorem sem_familyView {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {program : Code context grade ty}
    {law : LawFamily (HigherOrder.environment context) (HigherOrder.space ty)}
    (denotes : Sem (churchLawSubject context grade ty) program law)
    (interpretation : Interpretation environment result program) :
    familyView source environment result encode measurable law =
      ⟦interpretation⟧.precomp encode measurable := by
  obtain ⟨_, denoted, viewed⟩ :=
    lawFamilyDenotation source environment result encode measurable interpretation
  rw [(churchLawSubject context grade ty).functional denotes denoted, viewed]

/-- A law answer's viewed target is the source kernel at the encoded
parameters, under every interpretation of the source. -/
@[trust_claim] theorem law_target {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Answer (churchLawSubject context grade ty)
      (request.pullback (familyView source environment result encode measurable)) program)
    (interpretation : Interpretation environment result program) :
    familyView source environment result encode measurable answer.target =
      ⟦interpretation⟧.precomp encode measurable :=
  sem_familyView answer.denotation interpretation

/-- A law answer's viewed target is the source kernel at the encoded input,
under every interpretation of the source. -/
@[trust_claim] theorem law_target_apply {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Answer (churchLawSubject context grade ty)
      (request.pullback (familyView source environment result encode measurable)) program)
    (interpretation : Interpretation environment result program) (input : α) :
    familyView source environment result encode measurable answer.target input =
      ⟦interpretation⟧ (encode input) := by
  rw [law_target answer interpretation, Kernel.precomp_apply]

/-- A law answer holds of the source kernel under every interpretation of the
source: its witness satisfies the request there, and its exhibit realizes it. -/
@[trust_claim] theorem law_holds {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Answer (churchLawSubject context grade ty)
      (request.pullback (familyView source environment result encode measurable)) program)
    (interpretation : Interpretation environment result program) :
    ∃ witness, Sat request (⟦interpretation⟧.precomp encode measurable) witness ∧
      Realizes (Iface request) answer.exhibit witness := by
  have satisfied := (Request.pullback_sat _ _ _ _).mp answer.satisfaction
  rw [law_target answer interpretation] at satisfied
  exact ⟨answer.witness, satisfied, answer.realization⟩

/-- A law answer holds of its own viewed target: its witness satisfies the
request there, and its exhibit realizes it. No interpretation is chosen. -/
@[trust_claim] theorem law_holds_target {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Answer (churchLawSubject context grade ty)
      (request.pullback (familyView source environment result encode measurable)) program) :
    ∃ witness,
      Sat request (familyView source environment result encode measurable answer.target) witness ∧
        Realizes (Iface request) answer.exhibit witness :=
  ⟨answer.witness, (Request.pullback_sat _ _ _ _).mp answer.satisfaction, answer.realization⟩

/-- The view of a program's own law is its first-order kernel at the encoded
parameters. -/
@[trust_claim] theorem familyView_interpret {grade : Grade} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {program : Code context grade ty}
    (meaning : HigherOrder.FirstOrderInterpretation environment result program) :
    familyView source environment result encode measurable
        (Problib.QuasiBorel.Hom.comp (HigherOrder.Laws.embed grade (HigherOrder.space ty))
          (HigherOrder.interpret program meaning.interpretable)) =
      meaning.kernel.precomp encode measurable :=
  rfl

/-- A law answer holds of its source's first-order kernel: the answer's own
denotation says the source has a law, and its witness satisfies the request at
that law's kernel. No interpretation is supplied. -/
@[trust_claim] theorem law_view {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Answer (churchLawSubject context grade ty)
      (request.pullback (familyView source environment result encode measurable)) program) :
    ∃ (meaning : HigherOrder.FirstOrderInterpretation environment result program) (witness : _),
      Sat request (meaning.kernel.precomp encode measurable) witness ∧
        Realizes (Iface request) answer.exhibit witness := by
  obtain ⟨interpretable, equal⟩ := (sem_churchLaw_iff program answer.target).mp answer.denotation
  obtain ⟨witness, satisfied, realized⟩ := law_holds_target answer
  rw [equal] at satisfied
  exact ⟨⟨interpretable⟩, witness, satisfied, realized⟩

/-- A law answer's source is first-order interpretable: its denotation says
so. -/
@[trust_claim] theorem law_meaning {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    (answer : Answer (churchLawSubject context grade ty)
      (request.pullback (familyView source environment result encode measurable)) program) :
    HigherOrder.FirstOrderInterpretation environment result program :=
  (law_view answer).elim fun meaning _ => meaning

/-- A law answer's claim follows from its request at the source's first-order
kernel. -/
@[trust_claim] theorem law_view_of {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    {exhibit : RequestExh request}
    (meaning : HigherOrder.FirstOrderInterpretation environment result program)
    (holds : ∃ witness, Sat request (meaning.kernel.precomp encode measurable) witness ∧
      Realizes (Iface request) exhibit witness) :
    ∃ law witness, Sem (churchLawSubject context grade ty) program law ∧
      Sat (request.pullback (familyView source environment result encode measurable)) law witness ∧
      Realizes (Iface request) exhibit witness := by
  obtain ⟨witness, satisfied, realized⟩ := holds
  exact ⟨_, witness, lawDenotation program meaning.interpretable,
    (Request.pullback_sat _ _ _ _).mpr satisfied, realized⟩

/-- A law answer's claim follows from its request at the source kernel, under
any interpretation of the source. -/
@[trust_claim] theorem law_holds_of {grade : Grade} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {request : Request (Kernel source result.space)} {program : Code context grade ty}
    {exhibit : RequestExh request} (interpretation : Interpretation environment result program)
    (holds : ∃ witness, Sat request (⟦interpretation⟧.precomp encode measurable) witness ∧
      Realizes (Iface request) exhibit witness) :
    ∃ law witness, Sem (churchLawSubject context grade ty) program law ∧
      Sat (request.pullback (familyView source environment result encode measurable)) law witness ∧
      Realizes (Iface request) exhibit witness := by
  refine law_view_of (HigherOrder.FirstOrderInterpretation.ofInterpretation interpretation) ?_
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
  exact holds

/-- A sampler for a continuous model, delivered as Church code. -/
abbrev ChurchSampleAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) :=
  Answer (churchLawSubject context .prob ty)
    ((sampleRequest (churchFamily source environment result .prob encode measurable)).pullback
      (familyView source environment result encode measurable)) program

/-- A density against a stated reference, delivered as Church code. -/
abbrev ChurchDensityAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (grade : Grade)
    (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference) :=
  Answer (churchLawSubject context grade ty)
    ((densityRequest (churchDensityFamily environment result encode) reference).pullback
      (familyView source environment result encode measurable)) program

/-- A nonnegative expectation, delivered as Church code. -/
abbrev ChurchIntegralAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (grade : Grade)
    (program : Code context grade ty) (integrand : ty.denote base → ENNReal) :=
  Answer (churchLawSubject context grade ty)
    ((integralRequest (churchScalarFamily environment encode) integrand).pullback
      (familyView source environment result encode measurable)) program

/-- A finite signed expectation, delivered as Church code. -/
abbrev ChurchRealIntegralAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (grade : Grade)
    (program : Code context grade ty) (integrand : α → ty.denote base → Carrier) :=
  Answer (churchLawSubject context grade ty)
    ((realIntegralRequest (churchRealScalarFamily environment encode) integrand).pullback
      (familyView source environment result encode measurable)) program

/-- The sampling answer a delivery gives. A tool that rewrites a `normalize`
source into a program builds the delivery and hands it here. The law is read
only at the request's points. The interpretation only proves the answer, so it
never reaches compiled code. -/
@[macro_inline, trust_claim] def churchSampleAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {program : context ⊢ Prob ty}
    (interpretation : Interpretation environment result program)
    (deliverable : DeliverableAt environment result .prob encode measurable ⟦interpretation⟧) :
    ChurchSampleAnswer source environment result encode measurable program :=
  Answer.ofView (familyView source environment result encode measurable)
    (lawFamilyDenotation source environment result encode measurable interpretation)
    { exhibit := deliverable.program
      ledger := .nil
      holds := ⟨_, _, rfl,
        -- satisfaction
        ⟨rfl, fun input => by
        rw [Kernel.precomp_apply]
        exact interpretation.probability (encode input)⟩,
        -- realization
        deliverable.law⟩ }

/-- Sampling needs the source to be interpretable and a program denoting the same
kernel at the request's points. A generative source delivers itself; a
`normalize` source does not, and a tool supplies the rewrite, globally or on a
domain holding every encoded point. The plan is inlined, so the parameter
space, which only the proof reads, never reaches compiled code. -/
@[macro_inline, trust_claim] def samplePlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) :
    Refinement (ChurchSampleAnswer source environment result encode measurable program) :=
  Refinement.dependent (HigherOrder.Interpretable program) fun interpretable =>
    Refinement.dependent
        (DeliverableAt environment result .prob encode measurable
          (⟨interpretable⟩ : HigherOrder.FirstOrderInterpretation environment result program).kernel)
      fun deliverable =>
        Refinement.solved (Answer.ofView (familyView source environment result encode measurable)
          ⟨_, lawDenotation program interpretable, rfl⟩
          { exhibit := deliverable.program
            ledger := .nil
            holds := ⟨_, _, rfl,
              ⟨rfl, fun input => by
                rw [familyView_interpret source environment result encode measurable
                  ⟨interpretable⟩, Kernel.precomp_apply]
                exact HigherOrder.FirstOrderInterpretation.kernel_isProbability ⟨interpretable⟩
                  (encode input)⟩,
              deliverable.law⟩ })

/-- A density needs the source to be interpretable, a derivative against the stated
reference, and a delivery realizing it: a pure value under `churchDensityFamily`,
or deterministic code under `churchDensityCode`. -/
@[trust_claim] def densityPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty) (delivery : Interface (α → ty.denote base → ENNReal))
    (reference : Kernel source result.space) :
    Refinement (Answer (churchLawSubject context grade ty)
      ((densityRequest delivery reference).pullback
        (familyView source environment result encode measurable)) program) :=
  Refinement.dependent (HigherOrder.Interpretable program) fun interpretable =>
    Refinement.dependent
        (Kernel.RadonNikodymDerivative
          ((⟨interpretable⟩ : HigherOrder.FirstOrderInterpretation environment result program).kernel.precomp encode
            measurable) reference)
      fun derivative =>
        Refinement.dependent (Realizer delivery derivative.density)
          fun implementation =>
            Refinement.solved (Answer.ofView
              (familyView source environment result encode measurable)
              ⟨_, lawDenotation program interpretable, rfl⟩
              (densityAnswer (S := identitySubject _) rfl derivative implementation))

/-- A nonnegative expectation needs the source to be interpretable, the integral
law at every parameter, and a delivered scalar realizing it. -/
@[trust_claim] def integralPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty) (integrand : ty.denote base → ENNReal) :
    Refinement (ChurchIntegralAnswer source environment result encode measurable grade program
      integrand) :=
  Refinement.dependent (HigherOrder.Interpretable program) fun interpretable =>
    Refinement.dependent ((value : α → ENNReal) ×' ∀ parameter,
        lintegral ((⟨interpretable⟩ : HigherOrder.FirstOrderInterpretation environment result program).kernel.precomp
          encode measurable parameter) integrand = value parameter)
      fun law =>
        Refinement.dependent
            (Realizer (churchScalarFamily environment encode) law.1)
          fun implementation =>
            Refinement.solved (Answer.ofView
              (familyView source environment result encode measurable)
              ⟨_, lawDenotation program interpretable, rfl⟩
              (integralAnswer (S := identitySubject _) rfl law.2 implementation))

/-- A finite signed expectation needs the source to be interpretable, a finite
signed integral certificate at every parameter, and a delivered scalar. -/
@[trust_claim] def realIntegralPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty) (integrand : α → ty.denote base → Carrier) :
    Refinement (ChurchRealIntegralAnswer source environment result encode measurable grade program
      integrand) :=
  Refinement.dependent (HigherOrder.Interpretable program) fun interpretable =>
    Refinement.dependent ((value : α → Carrier) ×' ∀ parameter,
        HasRealIntegral ((⟨interpretable⟩ : HigherOrder.FirstOrderInterpretation environment result program).kernel.precomp
          encode measurable parameter) (integrand parameter) (value parameter))
      fun law =>
        Refinement.dependent
            (Realizer (churchRealScalarFamily environment encode) law.1)
          fun implementation =>
            Refinement.solved (Answer.ofView
              (familyView source environment result encode measurable)
              ⟨_, lawDenotation program interpretable, rfl⟩
              (realIntegralAnswer (S := identitySubject _) rfl law.2 implementation))

end Plans

end RePPL.Ag.Continuous
