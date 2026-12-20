module

public import RePPL.Api
public import RePPL.Inference.Exact.Encoded.LawHelpers
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Delivery
public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.Core.ProgramRewrite
public import RePPL.Inference.Core.RequestMetadata
public meta import RePPL.Inference.Core.RequestMetadata
meta import Trust.Claim

@[expose] public section

/-!
# Exact sampling at the law, and its encoded view

`exactSamplerAt` asks for probability code whose law is the target's at every
environment an encoding reaches. It is stated on the general meaning: the
context and the result are any types, and a safe program answers it for its own
law (`selfAt`).

It is the weighted sampling request asked of the sampler's draws at weight one
(`unitLane`, `sat_exactSamplerAt_iff_unit`).

`ExactSampler p` asks it at the subject's encoding: `Encoded.SampleAnswer` is
its class form. The surface constant and its metadata are declared here, so a
module that can name `ExactSampler` can ask it.

-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Sampler.Law

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- Request an exact sampler at the environments an encoding reaches: at every
parameter `x`, probability code whose law is the target's law at `encode x`. -/
noncomputable def exactSamplerAt {context : Ctx} {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) (result : Ty) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Delivery.requestAt encode .prob result

/-- A safe probability program is an exact sampler for its own law, at every
encoding. -/
@[macro_inline, trust_claim] def selfAt {context : Ctx} {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) {result : Ty} (program : Code context .prob result)
    (safe : Safe program Measure.Set.univ) :
    Core.Law.LawAnswer (exactSamplerAt encode result)
      program where
  exhibit := program
  holds := ⟨_, _, Core.Law.lawDenotation program safe, fun _ => rfl, ⟨safe, rfl⟩⟩

@[macro_inline, trust_claim] def ofLawRefines {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {result : Ty}
    {source target : Code context .prob result} (refines : Rewrite.LawRefines source target)
    (safe : Safe source Measure.Set.univ) :
    Core.Law.LawAnswer (exactSamplerAt encode result) source :=
  Core.Answer.ofLawRefines refines safe (selfAt encode target (refines.meaning safe).choose)

/-- Use the program of a completed rewrite as the exact sampler for a
probability model. In `derive using plan.exactSampler`, inference proves
the source safe. The rewrite supplies safety for the chosen sampler, so
there is no further search for an implementation of `plan.program`. -/
@[api extending, macro_inline, trust_claim] def _root_.RePPL.Inference.Core.ProgramRewrite.exactSampler
    {context : Ctx} {result : Ty} {source : Code context .prob result}
    (step : Core.ProgramRewrite source) {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    (safe : Safe source Measure.Set.univ) :
    Core.Law.LawAnswer (exactSamplerAt encode result) source :=
  ofLawRefines step.refines safe

variable {Γ : Ch.Syntax.Core.Ctx} {τ : Ch.Syntax.Type.Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {p : Ch.Syntax.Core.Code Γ .prob τ} {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}
  {measurable : Measure.MeasurableMap source e.space encode}

/-- An encoded exact sampler is a law answer at the environments its encoding
reaches, with the same code. -/
@[macro_inline, trust_claim] def toLaw
    (answer : Exact.Plan.ChurchSampleAnswer source e o encode measurable p) :
    Core.Law.LawAnswer
      (exactSamplerAt (Exact.Encoded.lawEncoding measurable) τ) p where
  exhibit := answer.exhibit
  holds :=
    let sourceSafe := (Exact.Plan.law_meaning answer).safe
    let samplerSafe := (Classical.choose answer.realization).safe
    ⟨_, _, Core.Law.lawDenotation p sourceSafe,
      fun parameter => congrArg (Laws.embed .prob (space τ))
        (Weighted.Law.sampled_law answer sourceSafe samplerSafe parameter),
      ⟨samplerSafe, rfl⟩⟩

/-- A law answer at the environments a first-order encoding reaches is an
encoded exact sampler, with the same code. -/
@[macro_inline, trust_claim] def ofLaw
    (answer : Core.Law.LawAnswer
      (exactSamplerAt (Exact.Encoded.lawEncoding measurable) τ) p) :
    Exact.Plan.ChurchSampleAnswer source e o encode measurable p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨sourceSafe, target⟩ :=
      (Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation
    obtain ⟨samplerSafe, law⟩ := answer.realization
    have satisfied := answer.satisfaction
    rw [target, law] at satisfied
    let program : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p := ⟨sourceSafe⟩
    let delivered : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o answer.exhibit :=
      ⟨samplerSafe⟩
    refine Exact.Plan.law_view_of program
      ⟨delivered.kernel.precomp encode measurable, ⟨?_, ?_⟩, delivered, rfl⟩
    · refine Measure.Kernel.ext fun parameter => ?_
      rw [Measure.Kernel.precomp_apply, Measure.Kernel.precomp_apply]
      unfold Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel
      rw [Ch.Meaning.FirstOrder.Values.firstOrderKernel_apply,
        Ch.Meaning.FirstOrder.Values.firstOrderKernel_apply]
      exact congrArg (Ch.Meaning.FirstOrder.Values.lawMeasure .sfin o) (satisfied parameter)
    · exact fun parameter => program.kernel_isProbability (encode parameter)

/-- `ofLaw` at a named carrier: the first-order reading of a law answer. -/
@[macro_inline, trust_claim] abbrev toKernel (o : Ch.Syntax.FirstOrder τ)
    (answer : Core.Law.LawAnswer
      (exactSamplerAt (Exact.Encoded.lawEncoding measurable) τ) p) :
    Exact.Plan.ChurchSampleAnswer source e o encode measurable p :=
  ofLaw answer

@[macro_inline, trust_claim] def samplePlan {X : Core.Law.QSpace}
    (encode : Hom X (environment Γ))
    (p : Ch.Syntax.Core.Code Γ .prob τ) :
    Refinement (Core.Law.LawAnswer
      (exactSamplerAt encode τ) p) :=
  Refinement.dependent (Safe p Measure.Set.univ) fun safe =>
    Refinement.dependent (Delivery.At encode .prob (Delivery.law p safe)) fun delivery =>
      Refinement.solved (Delivery.toAnswer safe delivery)

@[macro_inline] def deliverKernelAt
    (source : Measure.Space α) (e : Ch.Carrier.Space.FirstOrderContext Γ)
    (o : Ch.Syntax.FirstOrder τ := by first | assumption | first_order)
    (encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ)
    (measurable : Measure.MeasurableMap source e.space encode)
    (p : Ch.Syntax.Core.Code Γ .prob τ) (safe : Safe p Measure.Set.univ)
    (delivery : Exact.Plan.DeliverableAt e o .prob encode measurable
      (⟨safe⟩ : Safe.FirstOrder.FirstOrderInterpretation e o p).kernel) :
    Delivery.At (Exact.Encoded.lawEncoding measurable) .prob (Delivery.law p safe) :=
  Delivery.ofAnswer safe (toLaw
    (Exact.Plan.churchSampleAnswer source e o encode measurable ⟨safe⟩ delivery))

end RePPL.Inference.Exact.Sampler.Law

namespace RePPL.Inference.Exact.Encoded

open Probability Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Space

/-- Encoded `Answer` type alias behind `ExactSampler program`: wraps
`Sampler.Law.exactSamplerAt` over the inferred `Encoding source environment`,
requiring a normalized `Prob` λCh program whose law equals `program`'s law at
every encoded parameter.

Discharges safe denotation of `program`, safe `Prob` denotation of the
delivered exhibit, and exact fiberwise law equality (requiring `program` itself
to have grade `.prob`).

Surface users write `request s : ExactSampler program := derive` rather than
instantiating `source`, `environment`, and `encoding` manually, because those carrier
parameters are filled automatically during elaboration. -/
@[api requests]
abbrev SampleAnswer {α : Type} {context : Ctx} {ty : Ty} (source : Measure.Space α)
    (environment : FirstOrderContext context) (program : Code context .prob ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    (Sampler.Law.exactSamplerAt (lawEncoding encoding.measurable) ty) program

end RePPL.Inference.Exact.Encoded

/-- Surface request name for an exact sampler of a normalized `Prob` λCh
program `p`: delivers executable `Prob` λCh code whose probability distribution
equals `p`'s law identically at every parameter.

Requires `p` to denote a normalized `Prob` distribution everywhere on its
parameter domain, and discharges exact law equality between the delivered
exhibit and `p` (no weighting or normalization factor).

Surface syntax: `request s : ExactSampler p := derive` (elaborating to
`Requests.Encoded.SampleAnswer`), with executable code extracted via `#deliver s`. -/
@[api requests]
def RePPL.Inference.Exact.Plan.ExactSampler :
    RePPL.Inference.Core.RequestMetadata.State.Algorithms.Command.RequestName :=
  {}

namespace RePPL.Inference.Exact.Sampler.Law

request_metadata {
  key := ``exactSamplerAt
  constant := `RePPL.Inference.Exact.Plan.ExactSampler
  form := { answer := `RePPL.Inference.Exact.Encoded.SampleAnswer
            programs := #[`program] }
  construction := .law
  lawAnswer? := some `RePPL.Inference.Exact.Parameters.SampleAnswer
  printHeads := #[`RePPL.Inference.Exact.Encoded.SampleAnswer]
  explanation := "Exact Church sampler whose law is the target's at every parameter."
  reading := {
    noun := "an exact sampler for `{program}`"
    run := "each run returns a value"
    returns := "a value `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a probability distribution on \
      `{value}`, written ⟦`{program}` θ⟧. Runs of `{answer}` are distributed exactly as \
      ⟦`{program}` θ⟧: for any measurable `f ≥ 0`, the average of `f(x)` over runs is an \
      unbiased estimate of ∫ f d⟦`{program}` θ⟧." } }

request_facts {
  key := ``exactSamplerAt
  category := some .exactSampler
  plan? := some `RePPL.Inference.Exact.Sampler.Law.samplePlan }

end RePPL.Inference.Exact.Sampler.Law

namespace RePPL.Inference.Exact.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

abbrev SampleAnswer (program : Code context .prob ty) (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer
    (Sampler.Law.exactSamplerAt encoding.encode ty) program

end RePPL.Inference.Exact.Parameters
