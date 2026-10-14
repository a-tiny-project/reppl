import RePPL.Ag.Reflection.Presentation
import RePPL.Ag.Continuous.Differentiation
import RePPL.Ag.Continuous.Weighting
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ag.Continuous.Deterministic
import Problib.Inference.Presented
import Problib.Measure.Kernel.Presentation.Fiber
import RePPL.Ch.TypeNotation
import Trust.Claim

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

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference Problib.Analysis.Real
open Ch Ch.Semantics RePPL.Ag.Reflection

variable {α : Type} {source : Space α}

/-! ### Rules -/

/-- How answers on a presentation's joint rebuild answers on the presented
kernel. -/
@[trust_claim] structure TransportRule {β : Type} {result : Space β} {kernel : Kernel source result}
    (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (sourceRequest : Request (Kernel source result))
    (jointRequest : Request (Kernel source presentation.space)) where
  exhibit : RequestExh jointRequest → RequestExh sourceRequest
  sound : ∀ answer : CoreAnswer jointRequest presentation.joint,
    ∃ witness, Sat sourceRequest kernel witness ∧
      Realizes (Iface sourceRequest) (exhibit answer.exhibit) witness

/-- Every answer on the joint, carried by a rule, realizes a witness that
satisfies the source request at the presented kernel. -/
@[trust_claim] theorem presentation_transport {β : Type} {result : Space β} {kernel : Kernel source result}
    {presentation : Kernel.Presentation.{0, 0, 0} kernel}
    {sourceRequest : Request (Kernel source result)}
    {jointRequest : Request (Kernel source presentation.space)}
    (rule : TransportRule presentation sourceRequest jointRequest)
    (answer : CoreAnswer jointRequest presentation.joint) :
    ∃ witness, Sat sourceRequest kernel witness ∧
      Realizes (Iface sourceRequest) (rule.exhibit answer.exhibit) witness :=
  rule.sound answer

/-- The transported core answer. Its ledger is the joint answer's. -/
@[trust_claim] def CoreAnswer.ofPresentation {β : Type} {result : Space β} {kernel : Kernel source result}
    {presentation : Kernel.Presentation.{0, 0, 0} kernel}
    {sourceRequest : Request (Kernel source result)}
    {jointRequest : Request (Kernel source presentation.space)}
    (rule : TransportRule presentation sourceRequest jointRequest)
    (answer : CoreAnswer jointRequest presentation.joint) : CoreAnswer sourceRequest kernel where
  exhibit := rule.exhibit answer.exhibit
  ledger := answer.ledger
  holds := presentation_transport rule answer

/-- The transported answer names the Church program whose encoded kernel the
presentation presents. -/
@[trust_claim] def Answer.ofPresentation {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (interpretation : Interpretation environment result program)
    {presentation : Kernel.Presentation.{0, 0, 0} (⟦interpretation⟧.precomp encode measurable)}
    {sourceRequest : Request (Kernel source result.space)}
    {jointRequest : Request (Kernel source presentation.space)}
    (rule : TransportRule presentation sourceRequest jointRequest)
    (answer : CoreAnswer jointRequest presentation.joint) :
    Answer (churchLawSubject context grade ty)
      (sourceRequest.pullback (familyView source environment result encode measurable)) program :=
  Answer.ofView (familyView source environment result encode measurable)
    (lawFamilyDenotation source environment result encode measurable interpretation)
    { exhibit := rule.exhibit answer.exhibit
      ledger := answer.ledger
      holds := by
        obtain ⟨witness, satisfied, realized⟩ := rule.sound answer
        exact ⟨_, witness, rfl, satisfied, realized⟩ }

/-- A presented kernel is a probability wherever its joint is. -/
@[trust_claim] theorem presented_probability {β : Type} {result : Space β} {kernel : Kernel source result}
    (presentation : Kernel.Presentation.{0, 0, 0} kernel)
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
    {substitution : RePPL.Ch.Substitution source target}
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    ValueEvidence targetEnvironment result (value.subst substitution) :=
  ⟨subst_pure evidence.pure substitution measurable.pure,
    ValueMeasurable.subst (targetEnvironment := targetEnvironment) evidence.measurable
      substitution measurable.pure measurable.measurable⟩

/-! ### Sampler -/

section Sampler

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {grade : Grade} {program : Code context grade ty}

/-- Run a delivered joint, then return through the presentation. -/
@[trust_claim] def samplerOfJoint (presentation : ChurchPresentation environment result program)
    (joint : context ⊢ Prob presentation.trace) : context ⊢ Prob ty :=
  .bind joint (.ret presentation.ret)

/-- The interpretation of the sampler, from one of the delivered joint. -/
@[trust_claim] noncomputable def samplerInterpretation
    (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob presentation.trace}
    (jointInterpretation : Interpretation environment presentation.traceType joint) :
    Interpretation environment result (samplerOfJoint presentation joint) :=
  jointInterpretation.bind
    (Interpretation.ret presentation.ret presentation.evidence.retEvidence.measurable)

/-- Where the delivered joint's law agrees with the presentation's joint, the
sampler's law is the program's kernel, at any first-order interpretations of
the sampler and the joint. -/
@[trust_claim] theorem sampler_kernel (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
    {joint : context ⊢ Prob presentation.trace}
    (delivered : HigherOrder.FirstOrderInterpretation environment result
      (samplerOfJoint presentation joint))
    (jointInterpretation :
      HigherOrder.FirstOrderInterpretation environment presentation.traceType joint)
    (input : Env base context)
    (same : jointInterpretation.kernel input =
      ⟦presentation.evidence.jointInterpretation⟧ input) :
    delivered.kernel input = ⟦interpretation⟧ input := by
  refine (HigherOrder.FirstOrderInterpretation.kernel_bind_ret presentation.traceType _ delivered
    input (MeasurableMap.comp presentation.evidence.retEvidence.measurable
      (Space.pair_measurable (MeasurableMap.identity presentation.traceType.space)
        (MeasurableMap.constant presentation.traceType.space environment.space input)))).trans ?_
  refine (congrArg (fun measure => Measure.map measure _ _) same).trans ?_
  exact joint_pushforward presentation.evidence interpretation input

/-- The sampler's first-order interpretation, from one of the delivered joint
alone. -/
@[trust_claim] theorem samplerFirstOrder
    (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob presentation.trace}
    (jointInterpretation :
      HigherOrder.FirstOrderInterpretation environment presentation.traceType joint) :
    HigherOrder.FirstOrderInterpretation environment result (samplerOfJoint presentation joint) :=
  jointInterpretation.bind (.ofInterpretation
    (Interpretation.ret presentation.ret presentation.evidence.retEvidence.measurable))

/-- A delivered joint whose law agrees with the presentation's joint delivers
the program: the sampler built from its first-order interpretation has the
program's kernel. -/
@[trust_claim] theorem sampler_delivers
    (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
    {joint : context ⊢ Prob presentation.trace}
    (jointInterpretation :
      HigherOrder.FirstOrderInterpretation environment presentation.traceType joint)
    (input : Env base context)
    (same : jointInterpretation.kernel input =
      ⟦presentation.evidence.jointInterpretation⟧ input) :
    (samplerFirstOrder presentation jointInterpretation).kernel input = ⟦interpretation⟧ input :=
  sampler_kernel presentation interpretation _ jointInterpretation input same

/-- Where the delivered joint agrees with the presentation's joint, the sampler
denotes the program. -/
@[trust_claim] theorem sampler_apply (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
    {joint : context ⊢ Prob presentation.trace}
    (jointInterpretation : Interpretation environment presentation.traceType joint)
    (input : Env base context)
    (same : ⟦jointInterpretation⟧ input = ⟦presentation.evidence.jointInterpretation⟧ input) :
    ⟦samplerInterpretation presentation jointInterpretation⟧ input = ⟦interpretation⟧ input := by
  have law := sampler_kernel presentation interpretation
    (.ofInterpretation (samplerInterpretation presentation jointInterpretation))
    (.ofInterpretation jointInterpretation) input
    ((congrArg (fun kernel : Kernel _ _ => kernel input)
      (HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation jointInterpretation)).trans
        same)
  rwa [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law

/-- A delivery of the joint at the request's points is a delivery of the
program: run it, then return. -/
@[macro_inline, trust_claim] def DeliverableAt.ofPresentation
    (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (joint : DeliverableAt environment presentation.traceType .prob encode measurable
      ⟦presentation.evidence.jointInterpretation⟧) :
    DeliverableAt environment result .prob encode measurable ⟦interpretation⟧ :=
  ⟨samplerOfJoint presentation joint.program, by
    obtain ⟨jointInterpretation, law⟩ := joint.law
    exact ⟨samplerInterpretation presentation jointInterpretation, Kernel.ext fun parameter =>
      sampler_apply presentation interpretation jointInterpretation (encode parameter)
        (congrArg (fun kernel : Kernel source presentation.traceType.space => kernel parameter)
          law)⟩⟩

/-- The sampler rule: a Church sampler of the joint, followed by the return,
samples the program. -/
@[trust_claim] noncomputable def TransportRule.sample (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    TransportRule (presentation.toPresentation interpretation encode measurable)
      (sampleRequest (churchFamily source environment result .prob encode measurable))
      (sampleRequest (churchFamily source environment presentation.traceType .prob encode
        measurable)) where
  exhibit := samplerOfJoint presentation
  sound := by
    intro answer
    obtain ⟨witness, ⟨same, probability⟩, jointInterpretation, law⟩ := answer.holds
    subst same
    refine ⟨_, ⟨rfl, presented_probability
      (presentation.toPresentation interpretation encode measurable) probability⟩,
      samplerInterpretation presentation jointInterpretation, Kernel.ext fun parameter => ?_⟩
    exact sampler_apply presentation interpretation jointInterpretation (encode parameter)
      (congrArg (fun kernel : Kernel source presentation.traceType.space => kernel parameter) law)

end Sampler

/-- The kernel form of the sampler rule: a Uniform decoder of the joint,
followed by the return, decodes the presented kernel. -/
@[trust_claim] theorem sample_map {β τ : Type} {result : Space β} {trace : Space τ}
    {kernel : Kernel source result} {joint : Kernel source trace} {ret : α × τ → β}
    {retMeasurable : MeasurableMap (Space.product source trace) result ret}
    (presents : Kernel.Presents kernel joint ret retMeasurable)
    {jointDelivery : Interface (α × UnitInterval → τ)}
    {delivery : Interface (α × UnitInterval → β)} {decoder : α × UnitInterval → τ}
    (law : Sat (samplingRequest (source := source) jointDelivery) joint decoder) :
    Sat (samplingRequest (source := source) delivery) kernel
      (fun pair => ret (pair.1, decoder pair)) := by
  obtain ⟨decoderMeasurable, decodes⟩ := law
  refine ⟨MeasurableMap.comp retMeasurable (Space.pair_measurable
    (Space.first_measurable source unitBorel) decoderMeasurable), fun input => ?_⟩
  rw [← presents input, ← decodes input, Measure.map_comp]
  · exact MeasurableMap.comp decoderMeasurable (Kernel.pair_left_measurable input)
  · exact Kernel.section_measurable retMeasurable input

/-! ### Expectations -/

/-- The nonnegative expectation rule. The joint request integrates the returned
integrand against the joint with its input attached, so the integrand stays
input-free, as `integralRequest` requires. -/
@[trust_claim] noncomputable def TransportRule.integral {β : Type} {result : Space β}
    {kernel : Kernel source result} (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (delivery : Interface (α → ENNReal)) (integrand : β → ENNReal)
    (integrandMeasurable : ENNRealMeasurable result integrand) :
    TransportRule presentation.attached
      (integralRequest delivery integrand)
      (integralRequest delivery (fun pair => integrand (presentation.ret pair))) where
  exhibit := id
  sound := by
    intro answer
    obtain ⟨value, satisfied, realized⟩ := answer.holds
    exact ⟨value, fun input =>
      (Kernel.integral_map presentation.attached.presents integrandMeasurable input).trans
        (satisfied input), realized⟩

/-- The signed expectation rule. `realIntegralRequest`'s integrand may read
the input, so the joint request keeps the joint as it is. -/
@[trust_claim] noncomputable def TransportRule.realIntegral {β : Type} {result : Space β}
    {kernel : Kernel source result} (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (delivery : Interface (α → Carrier)) (integrand : α → β → Carrier)
    (integrandMeasurable : ∀ input, MeasurableMap result borel (integrand input)) :
    TransportRule presentation
      (realIntegralRequest delivery integrand)
      (realIntegralRequest delivery
        (fun input point => integrand input (presentation.ret (input, point)))) where
  exhibit := id
  sound := by
    intro answer
    obtain ⟨value, satisfied, realized⟩ := answer.holds
    exact ⟨value, fun input =>
      (Kernel.real_integral_map presentation.presents (integrandMeasurable input) input).mpr
        (satisfied input), realized⟩

/-! ### Weighted sampling -/

section Weighted

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {grade : Grade} {program : Code context grade ty}

/-- Weighted sampling at a Church family, as `ChurchWeightedUpToConstantAnswer`
states it. -/
@[trust_claim] noncomputable abbrev churchWeightedUpToConstantRequest (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Request (Kernel source result.space) :=
  qualify (sampleRequest (churchFamily source environment result .prob encode measurable))
    (churchFamily source environment (.product result .nnreal) .prob encode measurable)
    weightedUpToConstant

/-- The weighted draw's return: the presentation's return at the trace, paired
with the weight. -/
@[trust_claim] def weightedReturn (presentation : ChurchPresentation environment result program) :
    (context, presentation.trace × ℝ≥0) ⊢ ty × ℝ≥0 :=
  .pair (presentation.ret.subst (firstProjection (restTrace := .nnreal)))
    (.projectSecond (.var .head))

/-- Run a delivered weighted draw of the trace, then return its trace through
the presentation and keep its weight. -/
@[trust_claim] def weightedOfJoint (presentation : ChurchPresentation environment result program)
    (joint : context ⊢ Prob (presentation.trace × ℝ≥0)) :
    context ⊢ Prob (ty × ℝ≥0) :=
  .bind joint (.ret (weightedReturn presentation))

/-- The weighted draw's return is pure and measurable. -/
@[trust_claim] noncomputable def weightedReturnEvidence
    (presentation : ChurchPresentation environment result program) :
    ValueEvidence
      (FirstOrderContext.cons (FirstOrder.product presentation.traceType .nnreal) environment)
      (.product result .nnreal) (weightedReturn presentation) :=
  ⟨_, ValueMeasurable.pair
    (substitutedEvidence presentation.evidence.retEvidence
      (firstProjection_measurable (environment := environment)
        (firstTraceType := presentation.traceType) (restTraceType := .nnreal))).measurable
    (ValueMeasurable.snd (leftType := presentation.traceType) (rightType := .nnreal)
      (ValueMeasurable.var (FirstOrderContext.cons
        (FirstOrder.product presentation.traceType .nnreal) environment) .head))⟩

/-- The delivered weighted draw's kernel is the joint's weighted kernel pushed
forward along the weighted return, at any first-order interpretations of the
two programs. -/
@[trust_claim] theorem weighted_kernel (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob (presentation.trace × ℝ≥0)}
    (delivered : HigherOrder.FirstOrderInterpretation environment (.product result .nnreal)
      (weightedOfJoint presentation joint))
    (jointInterpretation : HigherOrder.FirstOrderInterpretation environment
      (.product presentation.traceType .nnreal) joint)
    (input : Env base context) :
    delivered.kernel input = (jointInterpretation.kernel input).map
      (fun draw => (weightedReturn presentation).eval base
        (weightedReturnEvidence presentation).pure (draw, input))
      (MeasurableMap.comp (weightedReturnEvidence presentation).measurable
        (Space.pair_measurable
          (MeasurableMap.identity (FirstOrder.product presentation.traceType .nnreal).space)
          (MeasurableMap.constant (FirstOrder.product presentation.traceType .nnreal).space
            environment.space input))) :=
  HigherOrder.FirstOrderInterpretation.kernel_bind_ret (.product presentation.traceType .nnreal) _
    delivered input _

/-- The delivered weighted draw is first-order interpretable when the joint's
weighted draw is. -/
@[trust_claim] theorem weightedFirstOrder
    (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob (presentation.trace × ℝ≥0)}
    (jointInterpretation : HigherOrder.FirstOrderInterpretation environment
      (.product presentation.traceType .nnreal) joint) :
    HigherOrder.FirstOrderInterpretation environment (.product result .nnreal)
      (weightedOfJoint presentation joint) :=
  jointInterpretation.bind (.ofInterpretation
    (Interpretation.ret (weightedReturn presentation)
      (weightedReturnEvidence presentation).measurable))

/-- The weighted draw delivered from a first-order joint has the joint's
weighted kernel pushed forward along the weighted return. -/
@[trust_claim] theorem weighted_delivers
    (presentation : ChurchPresentation environment result program)
    {joint : context ⊢ Prob (presentation.trace × ℝ≥0)}
    (jointInterpretation : HigherOrder.FirstOrderInterpretation environment
      (.product presentation.traceType .nnreal) joint)
    (input : Env base context) :
    (weightedFirstOrder presentation jointInterpretation).kernel input =
      (jointInterpretation.kernel input).map
        (fun draw => (weightedReturn presentation).eval base
          (weightedReturnEvidence presentation).pure (draw, input))
        (MeasurableMap.comp (weightedReturnEvidence presentation).measurable
          (Space.pair_measurable
            (MeasurableMap.identity (FirstOrder.product presentation.traceType .nnreal).space)
            (MeasurableMap.constant (FirstOrder.product presentation.traceType .nnreal).space
              environment.space input))) :=
  weighted_kernel presentation _ jointInterpretation input

/-- The weighted-sampling rule. The joint's weighted draw, returned through the
presentation with its weight kept, is properly weighted up to a constant for the
program with the same mass (`weightedUpToConstant_project`). -/
@[trust_claim] noncomputable def TransportRule.weighted (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    TransportRule (presentation.toPresentation interpretation encode measurable)
      (churchWeightedUpToConstantRequest source environment result encode measurable)
      (churchWeightedUpToConstantRequest source environment presentation.traceType encode measurable) where
  exhibit := weightedOfJoint presentation
  sound := by
    intro answer
    obtain ⟨candidate, ⟨exact, ⟨same, probability⟩, weighted⟩, jointInterpretation, law⟩ :=
      answer.holds
    subst same
    subst law
    have finite := jointInterpretation.meaning.sfinite.precomp encode measurable
    refine ⟨_, ⟨_, ⟨rfl, presented_probability
        (presentation.toPresentation interpretation encode measurable) probability⟩,
      weightedUpToConstant_project (presentation.toPresentation interpretation encode measurable).presents
        finite weighted⟩,
      jointInterpretation.bind (Interpretation.ret (weightedReturn presentation)
        (weightedReturnEvidence presentation).measurable), Kernel.ext fun parameter => ?_⟩
    have law := weighted_kernel presentation
      (.ofInterpretation (jointInterpretation.bind (Interpretation.ret (weightedReturn presentation)
        (weightedReturnEvidence presentation).measurable)))
      (.ofInterpretation jointInterpretation) (encode parameter)
    rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
      HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
    rw [Kernel.precomp_apply]
    refine law.trans ?_
    rw [Kernel.map_apply, Kernel.attach_apply, Measure.map_comp]
    apply RePPL.Ag.Reflection.map_congr_fun
    intro draw
    obtain ⟨point, weight⟩ := draw
    have projection := firstProjection_measurable (environment := environment)
      (firstTraceType := presentation.traceType) (restTraceType := .nnreal)
    refine Prod.ext ?_ rfl
    exact (eval_subst_pure presentation.evidence.retEvidence.pure _ projection.pure _
      ((point, weight), encode parameter)).trans
      (congrArg (presentation.ret.eval base presentation.evidence.retEvidence.pure)
        (firstProjection_eval projection.pure point weight (encode parameter)))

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

/-- The typed chain as a problib presented chain. -/
@[trust_claim] noncomputable def TypedChain.presented {β : Type} {result : Space β} (chain : TypedChain source result) :
    PresentedChain.{0, 0, 0} source result where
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
    Guarantee (Kernel source result) (TypedChain source result) :=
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
  ret : ChurchValue (FirstOrderContext.cons stateType environment) result

/-- The step reads the state at the encoded input. -/
@[trust_claim] theorem stepInput_measurable {state : Ty} (stateType : FirstOrder state)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source stateType.space)
      (FirstOrderContext.cons stateType environment).space
      (fun pair => (pair.2, encode pair.1)) :=
  Space.pair_measurable (Space.second_measurable source stateType.space)
    (MeasurableMap.comp measurable (Space.first_measurable source stateType.space))

/-- The chain a Church chain denotes under interpretations of its programs. -/
@[trust_claim] noncomputable def ChurchChain.denote (chain : ChurchChain environment result)
    (initialInterpretation : Interpretation environment chain.stateType chain.initial)
    (stepInterpretation :
      Interpretation (FirstOrderContext.cons chain.stateType environment) chain.stateType
        chain.step)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    TypedChain source result.space where
  state := chain.state
  stateType := chain.stateType
  initial := ⟦initialInterpretation⟧.precomp encode measurable
  step := ⟦stepInterpretation⟧.precomp (fun pair => (pair.2, encode pair.1))
    (stepInput_measurable chain.stateType encode measurable)
  ret := fun pair => chain.ret.eval (pair.2, encode pair.1)
  measurable := MeasurableMap.comp chain.ret.evidence.measurable
    (stepInput_measurable chain.stateType encode measurable)
  markov := fun _ => stepInterpretation.probability _
  initial_markov := fun _ => initialInterpretation.probability _

/-- Chain delivery as Church code. -/
@[implicit_reducible, trust_claim] def churchChainFamily (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Interface (TypedChain source result.space) where
  Exhibit := ChurchChain environment result
  realizes delivered chain :=
    ∃ initialInterpretation stepInterpretation,
      delivered.denote initialInterpretation stepInterpretation encode measurable = chain

/-- A chain for sampling at a Church family, qualified by presented invariant
convergence. -/
@[trust_claim] noncomputable abbrev churchChainRequest (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Request (Kernel source result.space) :=
  qualify (sampleRequest (churchFamily source environment result .prob encode measurable))
    (churchChainFamily source environment result encode measurable) presentedInvariantConvergent

/-- The chain of the program from a chain of the trace: the same states and
steps, with the presentation's return read at the chain's output. -/
@[trust_claim] noncomputable def chainOfJoint (presentation : ChurchPresentation environment result program)
    (chain : ChurchChain environment presentation.traceType) : ChurchChain environment result where
  state := chain.state
  stateType := chain.stateType
  initial := chain.initial
  step := chain.step
  ret := ⟨presentation.ret.subst (headSubstitution chain.ret.value),
    substitutedEvidence presentation.evidence.retEvidence
      (headSubstitution_measurable (environment := environment)
        (firstType := presentation.traceType) (firstTraceType := chain.stateType)
        chain.ret.evidence)⟩

/-- The chain rule. A chain whose output converges to the joint converges,
read through the return, to the program (`through_converges`). -/
@[trust_claim] noncomputable def TransportRule.chain (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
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
    refine ⟨(chainOfJoint presentation answer.exhibit).denote initialInterpretation
        stepInterpretation encode measurable,
      ⟨_, ⟨rfl, presented_probability
        (presentation.toPresentation interpretation encode measurable) probability⟩, ?_⟩,
      initialInterpretation, stepInterpretation, rfl⟩
    have through := through_converges
      (presentation.toPresentation interpretation encode measurable).presents _ convergent
    have equal : ((chainOfJoint presentation answer.exhibit).denote initialInterpretation
          stepInterpretation encode measurable).presented =
        (answer.exhibit.denote initialInterpretation stepInterpretation encode
          measurable).presented.through
          (presentation.toPresentation interpretation encode measurable).ret
          (presentation.toPresentation interpretation encode measurable).measurable := by
      simp only [TypedChain.presented, PresentedChain.through, ChurchChain.denote]
      congr 1
      funext pair
      have substitution := headSubstitution_measurable (environment := environment)
        (firstType := presentation.traceType) (firstTraceType := answer.exhibit.stateType)
        answer.exhibit.ret.evidence
      exact (eval_subst_pure presentation.evidence.retEvidence.pure _ substitution.pure _
        (pair.2, encode pair.1)).trans
        (congrArg (presentation.ret.eval base presentation.evidence.retEvidence.pure)
          (headSubstitution_eval answer.exhibit.ret.value substitution.pure pair.2
            (encode pair.1)))
    change PresentedInvariantConvergent _ _
    rw [equal]
    exact through

end Chain

/-! ### Gradient of an expectation -/

section Gradient

variable {θ : Ty} (euclidean : Euclidean θ) (valid : θ.denote base → Prop)

/-- The directional law read on a presentation. The joint certifies the
expectation of the returned value for one expectation function, and that
function is differentiated along every line. The return may read the
parameter, so its dependence is inside the differentiated function. -/
@[trust_claim] def PulledDirectionalLaw {τ : Type} {trace : Space τ}
    (joint : Kernel (euclidean.validSpace valid) trace)
    (ret : { point // valid point } × τ → selection.Carrier) (jet : DirectionalJet valid) : Prop :=
  ∃ expectation : θ.denote base → selection.Carrier,
    (∀ point : { point // valid point },
      HasRealIntegral (joint point) (fun sample => ret (point, sample)) (expectation point.val)) ∧
    ∀ point : { point // valid point },
      jet.value point = expectation point.val ∧
        DirectionalNeighborhood euclidean valid point.val ∧
          ∀ direction : θ.denote base,
            HasDirectionalDerivative expectation (euclidean.line point.val direction)
              (jet.derivative point direction)

/-- The directional law of a kernel is the pulled law of any presentation of
it. The integral clauses correspond by `Kernel.real_integral_map` with the
identity integrand, and the other clauses are the same statements about the
same expectation. -/
@[trust_claim] theorem gradient_of_expectation_transport {kernel : Kernel (euclidean.validSpace valid) borel}
    (presentation : Kernel.Presentation.{0, 0, 0} kernel) (jet : DirectionalJet valid) :
    DirectionalLaw euclidean valid kernel jet ↔
      PulledDirectionalLaw euclidean valid presentation.joint presentation.ret jet := by
  constructor
  · rintro ⟨expectation, integral, clauses⟩
    exact ⟨expectation, fun point =>
      (Kernel.real_integral_map presentation.presents (MeasurableMap.identity borel) point).mp
        (integral point), clauses⟩
  · rintro ⟨expectation, integral, clauses⟩
    exact ⟨expectation, fun point =>
      (Kernel.real_integral_map presentation.presents (MeasurableMap.identity borel) point).mpr
        (integral point), clauses⟩

/-- The gradient rule. An estimator certified for the pulled law estimates the
source's directional derivatives, so the exhibit is unchanged. -/
@[trust_claim] noncomputable def TransportRule.gradient {kernel : Kernel (euclidean.validSpace valid) borel}
    (presentation : Kernel.Presentation.{0, 0, 0} kernel) :
    TransportRule presentation
      (qualify (directionalRequest euclidean valid (semanticValue _))
        (churchDirectionalFamily euclidean valid) estimatesJet)
      (request (churchDirectionalFamily euclidean valid) fun joint family =>
        ∃ jet, PulledDirectionalLaw euclidean valid joint presentation.ret jet ∧
          estimatesJet jet family) where
  exhibit := id
  sound := by
    intro answer
    obtain ⟨family, ⟨jet, pulled, estimates⟩, realized⟩ := answer.holds
    exact ⟨family, ⟨jet,
      (gradient_of_expectation_transport euclidean valid presentation jet).mpr pulled, estimates⟩,
      realized⟩

end Gradient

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
  integrate : ChurchValue (FirstOrderContext.cons traceType environment) .nnreal →
    ChurchValue (FirstOrderContext.cons result environment) .nnreal
  sound : ∀ delivered density,
    (churchDensityFamily environment traceType encode).realizes delivered density →
    (churchDensityFamily environment result encode).realizes (integrate delivered)
      (Kernel.fiberDensity fiber density)

/-- The density rule. A density of the joint against a trace reference is
integrated over each output's fiber, which gives a density of the program
against the trace reference's image. `change` is a density of that image
against the requested reference, and the two multiply. -/
@[trust_claim] noncomputable def TransportRule.fiberDensity
    (presentation : ChurchPresentation environment result program)
    (interpretation : Interpretation environment result program)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {traceReference : Kernel source presentation.traceType.space}
    (traceFinite : Kernel.IsSFinite traceReference)
    (fiber : Kernel.FiberReference traceReference
      (presentation.toPresentation interpretation encode measurable).measurable)
    (evaluator : FiberEvaluator (environment := environment) presentation.traceType fiber encode)
    {reference : Kernel source result.space}
    (change : CoreAnswer (densityRequest (churchDensityFamily environment result encode) reference)
      (Kernel.imageReference traceReference traceFinite
        (presentation.toPresentation interpretation encode measurable).measurable)) :
    TransportRule (presentation.toPresentation interpretation encode measurable)
      (densityRequest (churchDensityFamily environment result encode) reference)
      (densityRequest (churchDensityFamily environment presentation.traceType encode)
        traceReference) where
  exhibit := fun delivered => ChurchValue.mul change.exhibit (evaluator.integrate delivered)
  sound := by
    intro answer
    obtain ⟨jointDensity, ⟨jointMeasurable, jointIsDensity⟩, jointRealized⟩ := answer.holds
    obtain ⟨changeDensity, ⟨changeMeasurable, changeIsDensity⟩, changeRealized⟩ := change.holds
    let derivative := (Kernel.FiberReference.derivative
      (presentation.toPresentation interpretation encode measurable).presents traceFinite fiber
      ⟨jointDensity, jointMeasurable, jointIsDensity⟩).trans
      ⟨changeDensity, changeMeasurable, changeIsDensity⟩
    refine ⟨derivative.density, ⟨derivative.density_measurable, derivative.reconstruct⟩, ?_⟩
    intro parameter value
    rw [ChurchValue.mul_eval_finite, changeRealized parameter value,
      evaluator.sound answer.exhibit jointDensity jointRealized parameter value]
    rfl

end Density

end RePPL.Ag.Continuous
