module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Presentation.Kernel
public import RePPL.Inference.Exact.Weighting
public import RePPL.Inference.Exact.Tools
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Inference.Exact.Deterministic
public import Probability.Inference.Presented
public import Probability.Measure.Kernel.Presentation.Fiber
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Transport of answers along presentations

A presentation of a kernel is a joint on a trace space and a return that pushes
the joint forward to the kernel. A `TransportRule` turns an answer about the
joint into an answer about the kernel. It maps the joint answer's exhibit to a
source exhibit and proves that the map carries every correct joint exhibit to a
correct source exhibit.

The rules cover the sampler, the two expectations, weighted sampling, chains
and the gradient of an expectation. Each is derived from the presentation
equation. The sampler, weighted and chain rules run the joint's delivery and
then the Church return, so their source exhibits are Church code. The
expectation and gradient rules keep the joint's exhibit, because the joint
answer already certifies the source's number.

A density does not move along a presentation alone. A trace density says
nothing about the density of its image unless the return's fibers carry a
reference, so no density rule exists here.
-/

namespace RePPL.Inference.Exact.Presentation

open RePPL.Inference.Exact.Requests

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Inference Probability.Analysis.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Exact.Presentation.Joint

variable {α : Type} {source : Space α}

/-! ### Rules -/

/-- How answers on a presentation's joint rebuild answers on the presented
kernel. -/
@[trust_claim] structure TransportRule {β : Type} {result : Space β} {kernel : Kernel source result}
    (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (sourceRequest : Core.Request (Kernel source result))
    (jointRequest : Core.Request (Kernel source presentation.space)) where
  exhibit : Core.Request.RequestExh jointRequest → Core.Request.RequestExh sourceRequest
  sound : ∀ answer : Core.Answer.CoreAnswer jointRequest presentation.joint,
    ∃ witness, Core.Request.Sat sourceRequest kernel witness ∧
      Core.Request.Realizes (Core.Request.Iface sourceRequest) (exhibit answer.exhibit) witness

/-- Every answer on the joint, carried by a rule, realizes a witness that
satisfies the source request at the presented kernel. -/
@[trust_claim] theorem presentation_transport {β : Type} {result : Space β}
    {kernel : Kernel source result} {presentation : Kernel.Presentation.{0, 0, 0} kernel}
    {sourceRequest : Core.Request (Kernel source result)}
    {jointRequest : Core.Request (Kernel source presentation.space)}
    (rule : TransportRule presentation sourceRequest jointRequest)
    (answer : Core.Answer.CoreAnswer jointRequest presentation.joint) :
    ∃ witness,
      Core.Request.Sat sourceRequest kernel witness ∧
        Core.Request.Realizes (Core.Request.Iface sourceRequest) (rule.exhibit answer.exhibit)
          witness :=
  rule.sound answer

/-- The transported core answer. -/
@[trust_claim] def CoreAnswer.ofPresentation {β : Type} {result : Space β}
    {kernel : Kernel source result} {presentation : Kernel.Presentation.{0, 0, 0} kernel}
    {sourceRequest : Core.Request (Kernel source result)}
    {jointRequest : Core.Request (Kernel source presentation.space)}
    (rule : TransportRule presentation sourceRequest jointRequest)
    (answer : Core.Answer.CoreAnswer jointRequest presentation.joint) :
    Core.Answer.CoreAnswer sourceRequest kernel where
  exhibit := rule.exhibit answer.exhibit
  holds := presentation_transport rule answer

/-- The transported answer names the Church program whose encoded kernel the
presentation presents. -/
@[trust_claim] def Answer.ofPresentation {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (interpretation : FirstOrderInterpretation environment result program)
    {presentation : Kernel.Presentation.{0, 0, 0}
      ((interpretation).kernel.precomp encode measurable)}
    {sourceRequest : Core.Request (Kernel source result.space)}
    {jointRequest : Core.Request (Kernel source presentation.space)}
    (rule : TransportRule presentation sourceRequest jointRequest)
    (answer : Core.Answer.CoreAnswer jointRequest presentation.joint) :
    Core.Law.LawAnswer
      (sourceRequest.pullback (Plan.familyView source environment result encode measurable))
      program :=
  { exhibit := rule.exhibit answer.exhibit
    holds := Plan.law_view_of interpretation (rule.sound answer) }

/-- A presented kernel is a probability wherever its joint is. -/
@[trust_claim] theorem presented_probability {β : Type} {result : Space β}
    {kernel : Kernel source result} (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (probability : ∀ input, Measure.IsProbability (presentation.joint input)) (input : α) :
    Measure.IsProbability (kernel input) := by
  rw [← presentation.presents input]
  exact (probability input).map (fun point => presentation.ret (input, point))
    (Kernel.section_measurable presentation.measurable input)

/-- A value substituted along a measurable substitution keeps its evidence. -/
@[trust_claim] def substitutedEvidence {source target : Ctx} {ty : Ty}
    {sourceEnvironment : FirstOrderContext source} {targetEnvironment : FirstOrderContext target}
    {result : FirstOrder ty} {value : source ⊢ ty}
    (evidence : ValueEvidence sourceEnvironment result value)
    {substitution : RePPL.Ch.Syntax.Binding.Substitution source target}
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    ValueEvidence targetEnvironment result (value.subst substitution) :=
  ⟨subst_pure evidence.pure substitution measurable.pure,
    ValueMeasurable.subst (targetEnvironment := targetEnvironment) evidence.measurable substitution
      measurable.pure measurable.measurable⟩

/-! ### Sampler -/

section Sampler

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {grade : Grade} {program : Code context grade ty}

/-- Run a delivered joint, then return through the presentation. -/
@[trust_claim] def samplerOfJoint (presentation : ChurchPresentation environment result program)
    (joint : context ⊢ Prob presentation.trace) : context ⊢ Prob ty :=
  ch% do
    let trace ← joint
    pure presentation.ret

/-- The sampler's first-order interpretation, from one of the delivered joint
alone. -/
@[trust_claim] theorem samplerFirstOrder
    (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob presentation.trace}
    (jointInterpretation : FirstOrderInterpretation environment presentation.traceType joint) :
    FirstOrderInterpretation environment result (samplerOfJoint presentation joint) :=
  jointInterpretation.bind (.ret presentation.evidence.retEvidence.pure)

/-- A delivered joint whose law agrees with the presentation's joint delivers
the program: the sampler built from its first-order interpretation has the
program's kernel. -/
@[trust_claim] theorem sampler_delivers
    (presentation : ChurchPresentation environment result program)
    (interpretation : FirstOrderInterpretation environment result program)
    {joint : context ⊢ Prob presentation.trace}
    (jointInterpretation : FirstOrderInterpretation environment presentation.traceType joint)
    (input : Env base context)
    (same : jointInterpretation.kernel input =
      (presentation.evidence.jointInterpretation).kernel input) :
    (samplerFirstOrder presentation jointInterpretation).kernel input =
      (interpretation).kernel input := by
  refine (FirstOrderInterpretation.kernel_bind_ret presentation.traceType _ (samplerFirstOrder
      presentation jointInterpretation)
      (FirstOrderInterpretation.ret presentation.evidence.retEvidence.pure) input
      (MeasurableMap.comp presentation.evidence.retEvidence.measurable
        (Space.pair_measurable (MeasurableMap.identity presentation.traceType.space)
          (MeasurableMap.constant presentation.traceType.space environment.space input)))).trans
    ?_
  refine (congrArg (fun measure => Measure.map measure _ _) same).trans ?_
  exact joint_pushforward presentation.evidence interpretation input

/-- A delivery of the joint at the request's points is a delivery of the
program: run it, then return. -/
@[macro_inline, trust_claim] def _root_.RePPL.Inference.Exact.Plan.DeliverableAt.ofPresentation
    (presentation : ChurchPresentation environment result program)
    (interpretation : FirstOrderInterpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (joint : Plan.DeliverableAt environment presentation.traceType .prob encode measurable
      (presentation.evidence.jointInterpretation).kernel) :
    Plan.DeliverableAt environment result .prob encode measurable (interpretation).kernel :=
  ⟨samplerOfJoint presentation joint.program, by
    obtain ⟨jointInterpretation, law⟩ := joint.law
    exact ⟨samplerFirstOrder presentation jointInterpretation,
      Kernel.ext fun parameter =>
        sampler_delivers presentation interpretation jointInterpretation (encode parameter)
          (congrArg (fun kernel : Kernel source presentation.traceType.space => kernel parameter)
            law)⟩⟩

/-- The sampler rule: a Church sampler of the joint, followed by the return,
samples the program. -/
@[trust_claim] noncomputable def TransportRule.sample
    (presentation : ChurchPresentation environment result program)
    (interpretation : FirstOrderInterpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    TransportRule (presentation.toPresentation interpretation encode measurable)
      (Plan.sampleRequest (Church.churchFamily source environment result .prob encode measurable))
      (Plan.sampleRequest (Church.churchFamily source environment presentation.traceType .prob
        encode measurable)) where
  exhibit := samplerOfJoint presentation
  sound := by
    intro answer
    obtain ⟨witness, ⟨same, probability⟩, jointInterpretation, law⟩ := answer.holds
    subst same
    refine ⟨_,
      ⟨rfl,
        presented_probability (presentation.toPresentation interpretation encode measurable)
          probability⟩,
      samplerFirstOrder presentation jointInterpretation, Kernel.ext fun parameter => ?_⟩
    exact sampler_delivers presentation interpretation jointInterpretation (encode parameter)
      (congrArg (fun kernel : Kernel source presentation.traceType.space => kernel parameter) law)

end Sampler

/-- The kernel form of the sampler rule: a Uniform decoder of the joint,
followed by the return, decodes the presented kernel. -/
@[trust_claim] theorem sample_map {β τ : Type} {result : Space β} {trace : Space τ}
    {kernel : Kernel source result} {joint : Kernel source trace} {ret : α × τ → β}
    {retMeasurable : MeasurableMap (Space.product source trace) result ret}
    (presents : Kernel.Presents kernel joint ret retMeasurable)
    {jointDelivery : Core.Request.Interface (α × UnitInterval → τ)}
    {delivery : Core.Request.Interface (α × UnitInterval → β)} {decoder : α × UnitInterval → τ}
    (law : Core.Request.Sat (samplingRequest (source := source) jointDelivery) joint decoder) :
    Core.Request.Sat (samplingRequest (source := source) delivery) kernel
      (fun pair => ret (pair.1, decoder pair)) := by
  obtain ⟨decoderMeasurable, decodes⟩ := law
  refine ⟨MeasurableMap.comp retMeasurable
      (Space.pair_measurable (Space.first_measurable source unitBorel) decoderMeasurable),
    fun input => ?_⟩
  rw [← presents input, ← decodes input, Measure.map_comp]
  · exact MeasurableMap.comp decoderMeasurable (Kernel.pair_left_measurable input)
  · exact Kernel.section_measurable retMeasurable input

/-! ### Expectations -/

/-- The nonnegative expectation rule. The joint request integrates the returned
integrand against the joint with its input attached, so the integrand stays
input-free, as `integralRequest` requires. -/
@[trust_claim] noncomputable def TransportRule.integral {β : Type} {result : Space β}
    {kernel : Kernel source result} (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (delivery : Core.Request.Interface (α → ENNReal)) (integrand : β → ENNReal)
    (integrandMeasurable : ENNRealMeasurable result integrand) :
    TransportRule presentation.attached (integralRequest delivery integrand)
      (integralRequest delivery (fun pair => integrand (presentation.ret pair))) where
  exhibit := id
  sound := by
    intro answer
    obtain ⟨value, satisfied, realized⟩ := answer.holds
    exact ⟨value,
      fun input =>
        (Kernel.integral_map presentation.attached.presents integrandMeasurable input).trans
          (satisfied input),
      realized⟩

/-- The signed expectation rule. `realIntegralRequest`'s integrand may read
the input, so the joint request keeps the joint as it is. -/
@[trust_claim] noncomputable def TransportRule.realIntegral {β : Type} {result : Space β}
    {kernel : Kernel source result} (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (delivery : Core.Request.Interface (α → Carrier)) (integrand : α → β → Carrier)
    (integrandMeasurable : ∀ input, MeasurableMap result borel (integrand input)) :
    TransportRule presentation (realIntegralRequest delivery integrand)
      (realIntegralRequest delivery
        (fun input point => integrand input (presentation.ret (input, point)))) where
  exhibit := id
  sound := by
    intro answer
    obtain ⟨value, satisfied, realized⟩ := answer.holds
    exact ⟨value,
      fun input =>
        (Kernel.real_integral_map presentation.presents (integrandMeasurable input) input).mpr
          (satisfied input),
      realized⟩

/-! ### Weighted sampling -/

section Weighted

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {grade : Grade} {program : Code context grade ty}

/-- Weighted sampling at a Church family, as `ChurchWeightedUpToConstantAnswer`
states it. -/
@[trust_claim] noncomputable abbrev churchWeightedUpToConstantRequest (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Core.Request (Kernel source result.space) :=
  Core.Guarantee.qualify
    (Plan.sampleRequest (Church.churchFamily source environment result .prob encode measurable))
    (Tools.churchWeightedFamily source environment result encode measurable)
    Weighting.weightedUpToConstant

/-- The weighted draw's return: the presentation's return at the trace, paired
with the weight. -/
@[trust_claim] def weightedReturn (presentation : ChurchPresentation environment result program) :
    (context, presentation.trace × ℝ≥0) ⊢ ty × ℝ≥0 :=
  ch% trace ⊢
    (presentation.ret.subst (firstProjection (restTrace := .real .nonneg)), trace.2)

/-- Run a delivered weighted draw of the trace, then return its trace through
the presentation and keep its weight. -/
@[trust_claim] def weightedOfJoint (presentation : ChurchPresentation environment result program)
    (joint : context ⊢ Prob (presentation.trace × ℝ≥0)) : context ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let trace ← joint
    pure (weightedReturn presentation)

/-- The weighted draw's return is pure and measurable. -/
@[trust_claim] noncomputable def weightedReturnEvidence
    (presentation : ChurchPresentation environment result program) :
    ValueEvidence
      (FirstOrderContext.cons (FirstOrder.product presentation.traceType (.real .nonneg))
        environment)
      (.product result (.real .nonneg)) (weightedReturn presentation) :=
  ⟨_,
    ValueMeasurable.pair
      (substitutedEvidence presentation.evidence.retEvidence
        (firstProjection_measurable (environment := environment)
          (firstTraceType := presentation.traceType) (restTraceType := .real .nonneg))).measurable
      (ValueMeasurable.snd (leftType := presentation.traceType) (rightType := .real .nonneg)
        (ValueMeasurable.var
          (FirstOrderContext.cons (FirstOrder.product presentation.traceType (.real .nonneg))
            environment)
          .head))⟩

/-- The delivered weighted draw has a first-order reading when the joint's
weighted draw does. -/
@[trust_claim] theorem weightedFirstOrder
    (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob (presentation.trace × ℝ≥0)}
    (jointInterpretation : FirstOrderInterpretation environment
      (.product presentation.traceType (.real .nonneg)) joint) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (weightedOfJoint presentation joint) :=
  jointInterpretation.bind (.ret (weightedReturnEvidence presentation).pure)

/-- The weighted draw delivered from a first-order joint has the joint's
weighted kernel pushed forward along the weighted return. -/
@[trust_claim] theorem weighted_delivers
    (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob (presentation.trace × ℝ≥0)}
    (jointInterpretation : FirstOrderInterpretation environment
      (.product presentation.traceType (.real .nonneg)) joint)
    (input : Env base context) :
    (weightedFirstOrder presentation jointInterpretation).kernel input =
      (jointInterpretation.kernel input).map
        (fun draw =>
          (weightedReturn presentation).eval base (weightedReturnEvidence presentation).pure
            (draw, input))
        (MeasurableMap.comp (weightedReturnEvidence presentation).measurable
          (Space.pair_measurable
            (MeasurableMap.identity
              (FirstOrder.product presentation.traceType (.real .nonneg)).space)
            (MeasurableMap.constant
              (FirstOrder.product presentation.traceType (.real .nonneg)).space environment.space
              input))) :=
  FirstOrderInterpretation.kernel_bind_ret (.product presentation.traceType (.real .nonneg)) _
    (weightedFirstOrder presentation jointInterpretation) (FirstOrderInterpretation.ret
        (weightedReturnEvidence presentation).pure) input _

/-- The weighted-sampling rule. The joint's weighted draw, returned through the
presentation with its weight kept, is properly weighted up to a constant for the
program with the same mass (`weightedUpToConstant_project`). -/
@[trust_claim] noncomputable def TransportRule.weighted
    (presentation : ChurchPresentation environment result program)
    (interpretation : FirstOrderInterpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    TransportRule (presentation.toPresentation interpretation encode measurable)
      (churchWeightedUpToConstantRequest source environment result encode measurable)
      (churchWeightedUpToConstantRequest source environment presentation.traceType encode
        measurable) where
  exhibit := weightedOfJoint presentation
  sound := by
    intro answer
    obtain ⟨candidate, ⟨exact, ⟨same, probability⟩, weighted⟩, jointInterpretation, law⟩ :=
      answer.holds
    subst same
    subst law
    have castMeasurable : MeasurableMap
        (FirstOrder.product presentation.traceType (.real .nonneg)).space
        (Space.product presentation.traceType.space nonnegativeBorel)
        (fun draw => (draw.1, draw.2)) := by
      change MeasurableMap (Space.product presentation.traceType.space (realSpace .nonneg))
        (Space.product presentation.traceType.space nonnegativeBorel) (fun draw => draw)

      exact MeasurableMap.identity _
    have finite : Kernel.IsSFinite ((jointInterpretation.kernel).precomp encode measurable) :=
      (jointInterpretation.kernel_isSFinite.map _ castMeasurable).precomp encode measurable
    refine ⟨_,
      ⟨_,
        ⟨rfl,
          presented_probability (presentation.toPresentation interpretation encode measurable)
            probability⟩,
        Weighting.weightedUpToConstant_project
          (presentation.toPresentation interpretation encode measurable).presents finite weighted⟩,
      weightedFirstOrder presentation jointInterpretation, Kernel.ext fun parameter => ?_⟩
    have law := weighted_delivers presentation jointInterpretation (encode parameter)
    simp only [Kernel.precomp_apply, Kernel.map]
    rw [law]
    apply RePPL.Inference.Exact.Presentation.Joint.map_congr_fun
    intro draw
    obtain ⟨point, weight⟩ := draw
    have projection := firstProjection_measurable (environment := environment)
      (firstTraceType := presentation.traceType) (restTraceType := .real .nonneg)
    refine Prod.ext ?_ (by simp only [weightedReturn, phrase_eval, Var.get] <;> rfl)
    simp only [weightedReturn, phrase_eval]
    exact (eval_subst_pure presentation.evidence.retEvidence.pure _ projection.pure _
        ((point, weight), encode parameter)).trans
      (congrArg (presentation.ret.eval base presentation.evidence.retEvidence.pure)
        (firstProjection_eval projection.pure point weight (encode parameter)))
    case rightMeasurable =>
      exact MeasurableMap.comp
        (Kernel.section_measurable
          (returnDraw_measurable
            (presentation.toPresentation interpretation encode measurable).measurable) parameter)
        castMeasurable

end Weighted

/-! ### Chains -/

/-- A presented chain whose states are the values of a first-order Church type.
Indexing the state by a type keeps the chain in `Type`, as a guarantee's
candidate must be. -/
@[trust_claim] structure TypedChain (source : Space α) {β : Type} (result : Space β) : Type where
  state : Ty
  stateType : FirstOrder state
  initial : Kernel source stateType.space
  step : Kernel (Space.product source stateType.space) stateType.space
  ret : α × state.denote base → β
  measurable : MeasurableMap (Space.product source stateType.space) result ret
  markov : ∀ point, Measure.IsProbability (step point)
  initial_markov : ∀ input, Measure.IsProbability (initial input)

/-- The typed chain as a probability presented chain. -/
@[trust_claim] noncomputable def TypedChain.presented {β : Type} {result : Space β}
    (chain : TypedChain source result) : PresentedChain.{0, 0, 0} source result where
  State := chain.state.denote base
  space := chain.stateType.space
  initial := chain.initial
  step := chain.step
  ret := chain.ret
  measurable := chain.measurable
  markov := chain.markov
  initial_markov := chain.initial_markov

/-- Presented invariant convergence as a guarantee on a chain delivered for a
sampling request. -/
@[trust_claim] def presentedInvariantConvergent {β : Type} {result : Space β} :
    Core.Guarantee (Kernel source result) (TypedChain source result) :=
  fun target chain => PresentedInvariantConvergent target chain.presented

section Chain

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {grade : Grade} {program : Code context grade ty}

/-- A chain delivered as Church code over a first-order state type: an initial
program, a step program and a pure return. -/
@[trust_claim] structure ChurchChain {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) : Type where
  state : Ty
  stateType : FirstOrder state
  initial : context ⊢ Prob state
  step : (context, state) ⊢ Prob state
  ret : Plan.ChurchValue (FirstOrderContext.cons stateType environment) result

/-- The step reads the state at the encoded input. -/
@[trust_claim] theorem stepInput_measurable {state : Ty} (stateType : FirstOrder state)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source stateType.space)
      (FirstOrderContext.cons stateType environment).space (fun pair => (pair.2, encode pair.1)) :=
  Space.pair_measurable (Space.second_measurable source stateType.space)
    (MeasurableMap.comp measurable (Space.first_measurable source stateType.space))

/-- The chain a Church chain denotes under first-order interpretations of its
programs: their kernels, read at the encoded input. -/
@[trust_claim] noncomputable def ChurchChain.denoteKernel (chain : ChurchChain environment result)
    (initialInterpretation : FirstOrderInterpretation environment chain.stateType chain.initial)
    (stepInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons chain.stateType environment) chain.stateType chain.step)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    TypedChain source result.space where
  state := chain.state
  stateType := chain.stateType
  initial := initialInterpretation.kernel.precomp encode measurable
  step := stepInterpretation.kernel.precomp (fun pair => (pair.2, encode pair.1))
    (stepInput_measurable chain.stateType encode measurable)
  ret := fun pair => chain.ret.eval (pair.2, encode pair.1)
  measurable := MeasurableMap.comp chain.ret.evidence.measurable
    (stepInput_measurable chain.stateType encode measurable)
  markov := fun _ => stepInterpretation.kernel_isProbability _
  initial_markov := fun _ => initialInterpretation.kernel_isProbability _

/-- Chain delivery as Church code. -/
@[implicit_reducible, trust_claim] def churchChainFamily (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Core.Request.Interface (TypedChain source result.space) where
  Exhibit := ChurchChain environment result
  realizes delivered chain :=
    ∃ initialInterpretation stepInterpretation,
      delivered.denoteKernel initialInterpretation stepInterpretation encode measurable = chain

/-- A chain for sampling at a Church family, qualified by presented invariant
convergence. -/
@[trust_claim] noncomputable abbrev churchChainRequest (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Core.Request (Kernel source result.space) :=
  Core.Guarantee.qualify
    (Plan.sampleRequest (Church.churchFamily source environment result .prob encode measurable))
    (churchChainFamily source environment result encode measurable) presentedInvariantConvergent

/-- The chain of the program from a chain of the trace: the same states and
steps, with the presentation's return read at the chain's output. -/
@[trust_claim] noncomputable def chainOfJoint
    (presentation : ChurchPresentation environment result program)
    (chain : ChurchChain environment presentation.traceType) : ChurchChain environment result where
  state := chain.state
  stateType := chain.stateType
  initial := chain.initial
  step := chain.step
  ret :=
    ⟨presentation.ret.subst (headSubstitution chain.ret.value),
      substitutedEvidence presentation.evidence.retEvidence
        (headSubstitution_measurable (environment := environment)
          (firstType := presentation.traceType) (firstTraceType := chain.stateType)
          chain.ret.evidence)⟩

/-- The chain rule. A chain whose output converges to the joint converges,
read through the return, to the program (`through_converges`). -/
@[trust_claim] noncomputable def TransportRule.chain
    (presentation : ChurchPresentation environment result program)
    (interpretation : FirstOrderInterpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    TransportRule (presentation.toPresentation interpretation encode measurable)
      (churchChainRequest source environment result encode measurable)
      (churchChainRequest source environment presentation.traceType encode measurable) where
  exhibit := chainOfJoint presentation
  sound := by
    intro answer
    obtain ⟨candidate, ⟨exact, ⟨same, probability⟩, convergent⟩, initialInterpretation,
      stepInterpretation, law⟩ := answer.holds
    subst same
    subst law
    refine ⟨(chainOfJoint presentation answer.exhibit).denoteKernel initialInterpretation
        stepInterpretation encode measurable,
      ⟨_,
        ⟨rfl,
          presented_probability (presentation.toPresentation interpretation encode measurable)
            probability⟩,
        ?_⟩,
      initialInterpretation, stepInterpretation, rfl⟩
    have through := through_converges
      (presentation.toPresentation interpretation encode measurable).presents _ convergent
    have equal : ((chainOfJoint presentation answer.exhibit).denoteKernel initialInterpretation
          stepInterpretation encode measurable).presented =
        (answer.exhibit.denoteKernel initialInterpretation stepInterpretation encode
            measurable).presented.through
          (presentation.toPresentation interpretation encode measurable).ret
          (presentation.toPresentation interpretation encode measurable).measurable := by
      simp only [TypedChain.presented, PresentedChain.through, ChurchChain.denoteKernel]
      congr 1
      funext pair
      have substitution := headSubstitution_measurable (environment := environment)
        (firstType := presentation.traceType) (firstTraceType := answer.exhibit.stateType)
        answer.exhibit.ret.evidence
      exact (eval_subst_pure presentation.evidence.retEvidence.pure _ substitution.pure _
          (pair.2, encode pair.1)).trans
        (congrArg (presentation.ret.eval base presentation.evidence.retEvidence.pure)
          (headSubstitution_eval answer.exhibit.ret.value substitution.pure pair.2 (encode pair.1)))
    change PresentedInvariantConvergent _ _
    rw [equal]
    exact through

end Chain


/-! ### Density through a fiber reference -/

section Density

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {grade : Grade} {program : Code context grade ty}

/-- A Church evaluator of a fiber integral. It turns a delivered density of
the trace into a delivered density of the output, and it realizes the fiber
integral of whatever density the trace delivery realizes. -/
@[trust_claim] structure FiberEvaluator {trace : Ty} (traceType : FirstOrder trace)
    {ret : α × trace.denote base → ty.denote base}
    {retMeasurable : MeasurableMap (Space.product source traceType.space) result.space ret}
    {traceReference : Kernel source traceType.space}
    (fiber : Kernel.FiberReference traceReference retMeasurable)
    (encode : α → Env base context) where
  integrate : Plan.ChurchValue (FirstOrderContext.cons traceType environment) (.real .nonneg) →
    Plan.ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)
  sound : ∀ delivered density,
    (Plan.churchDensityFamily environment traceType encode).realizes delivered density →
    (Plan.churchDensityFamily environment result encode).realizes (integrate delivered)
      (Kernel.fiberDensity fiber density)

/-- The density rule. A density of the joint against a trace reference is
integrated over each output's fiber, which gives a density of the program
against the trace reference's image. `change` is a density of that image
against the requested reference, and the two multiply. -/
@[trust_claim] noncomputable def TransportRule.fiberDensity
    (presentation : ChurchPresentation environment result program)
    (interpretation : FirstOrderInterpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {traceReference : Kernel source presentation.traceType.space}
    (traceFinite : Kernel.IsSFinite traceReference)
    (fiber : Kernel.FiberReference traceReference
      (presentation.toPresentation interpretation encode measurable).measurable)
    (evaluator : FiberEvaluator (environment := environment) presentation.traceType fiber encode)
    {reference : Kernel source result.space}
    (change : Core.Answer.CoreAnswer
      (densityRequest (Plan.churchDensityFamily environment result encode) reference)
      (Kernel.imageReference traceReference traceFinite
        (presentation.toPresentation interpretation encode measurable).measurable)) :
    TransportRule (presentation.toPresentation interpretation encode measurable)
      (densityRequest (Plan.churchDensityFamily environment result encode) reference)
      (densityRequest (Plan.churchDensityFamily environment presentation.traceType encode)
        traceReference) where
  exhibit := fun delivered => Plan.ChurchValue.mul change.exhibit (evaluator.integrate delivered)
  sound := by
    intro answer
    obtain ⟨jointDensity, ⟨jointMeasurable, jointIsDensity⟩, jointRealized⟩ := answer.holds
    obtain ⟨changeDensity, ⟨changeMeasurable, changeIsDensity⟩, changeRealized⟩ := change.holds
    let derivative :=
      (Kernel.FiberReference.derivative
          (presentation.toPresentation interpretation encode measurable).presents traceFinite fiber
          ⟨jointDensity, jointMeasurable, jointIsDensity⟩).trans
        ⟨changeDensity, changeMeasurable, changeIsDensity⟩
    refine ⟨derivative.density, ⟨derivative.density_measurable, derivative.reconstruct⟩, ?_⟩
    intro parameter value
    rw [Plan.ChurchValue.mul_eval_finite, changeRealized parameter value,
      evaluator.sound answer.exhibit jointDensity jointRealized parameter value]
    rfl

end Density

end RePPL.Inference.Exact.Presentation
