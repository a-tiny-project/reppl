module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.SMC.Forms.PseudoMarginal
public import RePPL.Inference.Weighted.Estimate
public import Probability.Inference.ParticleMCMC
meta import Trust.Claim
public import RePPL.Inference.SMC.Encoded

@[expose] public section

/-! Particle marginal Metropolis–Hastings as Church code.

PMMH targets a model that joins a parameter `θ` with a latent value `x`. Its
estimator is a sequential Monte Carlo run at `θ`, and there are two forms.

The parameter-only form keeps a population's mean weight as its estimate and
returns `θ`. It is `pseudoMarginalPlan`, whose estimator is a density
estimate's exhibit. `UnbiasedDensity.ofPopulation` proves a population read at
its mean weight unbiased, jointly in the parameters and `θ`, and
`UnbiasedDensity.toAnswer` delivers it as the plan's density estimate.

The joint form keeps one weighted draw `(x, ŵ)` beside `θ` and returns
`(θ, x)`. Its state is `(θ, (x, ŵ))`, and one step proposes `θ'`, draws a fresh
`(x', ŵ')` at `θ'`, and runs the landed Metropolis step with the carried `ŵ` as
the weight (`Code.pmmhStep`). The step's law is Probability's
`pseudoMarginalKernel` with the carried weight as the estimate
(`pmmhStep_delivers`). `pmmhPlan` answers the chain request for a model that is the
prior joined with an inner kernel, when the estimator's draws are properly
weighted for that kernel (`ProperlyWeightedInner`). The extended target's law at
`(θ, x)` is then the model (`pseudo_marginal_joint`). -/

set_option autoImplicit false

namespace RePPL.Ch

/-- Propose a parameter from the state's parameter, draw a weighted value at the
proposal, and pair them. -/
@[trust_claim] def Syntax.Core.Code.pmmhProposal {context : Ctx} {ty latent : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)) :
    (context, ty × latent × ℝ≥0) ⊢ Prob (ty × latent × ℝ≥0) :=
  ch% state ⊢ do
    let current ← pure state.1
    let proposed ← proposal.rename (Binding.Renaming.lift (Binding.Renaming.weaken (.product ty (.product latent
      (.real .nonneg)))))
    let estimate ← (estimator.rename
      (Binding.Renaming.lift (Binding.Renaming.weaken (.product ty (.product latent (.real .nonneg)))))).rename
        (Binding.Renaming.lift (Binding.Renaming.weaken ty))
    pure (proposed, estimate)

/-- One PMMH step: the Metropolis step on the state, weighted by the weight of
the draw it carries. -/
@[trust_claim] def Syntax.Core.Code.pmmhStep {context : Ctx} {ty latent : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)) :
    (context, ty × latent × ℝ≥0) ⊢ Prob (ty × latent × ℝ≥0) :=
  Code.mhStep (Code.pmmhProposal proposal estimator) (ch% state ⊢ toReal state.2.2)

/-- The proposed parameter and its draw, paired beneath their binders. -/
@[trust_claim] theorem Syntax.Core.Code.pmmhPair_pure {context : Ctx} {ty latent : Type.Ty}
    (total : ty.total = true) (latentTotal : latent.total = true) :
    Pure (.pair (.var (.tail .head)) (.var .head) :
      (context, ty, latent × ℝ≥0) ⊢ ty × latent × ℝ≥0) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Type.Ty.total]

/-- The weight carried by the state, read as a real. -/
@[trust_claim] theorem Syntax.Core.Code.pmmhWeight_pure {context : Ctx} {ty latent : Type.Ty}
    (total : ty.total = true) (latentTotal : latent.total = true) :
    Pure (.widen (e := .all) rfl (.snd (.snd (.var .head))) :
      (context, ty × latent × ℝ≥0) ⊢ ℝ) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Type.Ty.total]

/-- The parameter the state carries. -/
@[trust_claim] theorem Syntax.Core.Code.pmmhPoint_pure {context : Ctx} {ty latent : Type.Ty}
    (total : ty.total = true) (latentTotal : latent.total = true) :
    Pure (.fst (.var .head) : (context, ty × latent × ℝ≥0) ⊢ ty) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Type.Ty.total]

end RePPL.Ch

namespace RePPL.Inference.SMC.Particle.Program

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference

@[trust_claim] theorem pmmhPair_measurable {context : Ch.Syntax.Core.Ctx}
    {ty latent : Ch.Syntax.Type.Ty} (environment : Ch.Carrier.Space.FirstOrderContext context)
    (result : Ch.Syntax.FirstOrder ty) (latentType : Ch.Syntax.FirstOrder latent) :
    Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons (.product latentType (.real .nonneg))
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      (.product result (.product latentType (.real .nonneg)))
      (.pair (.var (.tail .head)) (.var .head))
      (Ch.Syntax.Core.Code.pmmhPair_pure result.total latentType.total) :=
  Ch.Meaning.Space.ValueMeasurable.pair (Ch.Meaning.Space.ValueMeasurable.var _ (.tail .head))
    (Ch.Meaning.Space.ValueMeasurable.var _ .head)

@[trust_claim] theorem pmmhWeight_measurable {context : Ch.Syntax.Core.Ctx}
    {ty latent : Ch.Syntax.Type.Ty} (environment : Ch.Carrier.Space.FirstOrderContext context)
    (result : Ch.Syntax.FirstOrder ty) (latentType : Ch.Syntax.FirstOrder latent) :
    Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons
        (.product result (.product latentType (.real .nonneg))) environment)
      (.real .all) (.widen (e := .all) rfl (.snd (.snd (.var .head))))
      (Ch.Syntax.Core.Code.pmmhWeight_pure result.total latentType.total) :=
  Ch.Meaning.Space.ValueMeasurable.unary (.widen (e := .all) rfl)
    (Ch.Meaning.Space.ValueMeasurable.snd (leftType := latentType) (rightType := (.real .nonneg))
      (Ch.Meaning.Space.ValueMeasurable.snd (leftType := result)
        (rightType := .product latentType (.real .nonneg))
        (Ch.Meaning.Space.ValueMeasurable.var
          (Ch.Carrier.Space.FirstOrderContext.cons
            (.product result (.product latentType (.real .nonneg))) environment)
          .head)))

section FirstOrderSteps

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Exact.Weighting (sectionAt sectionAt_apply sectionAtFinite)

variable {context : Ch.Syntax.Core.Ctx} {ty latent : Ch.Syntax.Type.Ty}
  {environment : Ch.Carrier.Space.FirstOrderContext context} {result : Ch.Syntax.FirstOrder ty}
  {latentType : Ch.Syntax.FirstOrder latent}

/-- After the proposed parameter, the PMMH proposal draws a weighted value at
it and pairs them. Its return is a pure value. -/
@[trust_claim] theorem pmmhDrawFirstOrder (environment : Ch.Carrier.Space.FirstOrderContext context)
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.product latentType (.real .nonneg)) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons
            (.product result (.product latentType (.real .nonneg))) environment)))
      (.product result (.product latentType (.real .nonneg)))
      (.bind
        ((estimator.rename (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken
            (.product ty (.product latent (.real .nonneg)))))).rename
          (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken ty)))
        (.ret (.pair (.var (.tail .head)) (.var .head)))) :=
  ((estimatorMeaning.rename _
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons
            (.product result (.product latentType (.real .nonneg))) environment))).rename
      _ _).bind
    (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.pmmhPair_pure
      (context := ty :: .product ty (.product latent (.real .nonneg)) :: context) result.total
      latentType.total))

/-- After reading the state's parameter, the PMMH proposal proposes a parameter
and draws at it. -/
@[trust_claim] theorem pmmhProposalRest (environment : Ch.Carrier.Space.FirstOrderContext context)
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.product latentType (.real .nonneg)) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons
          (.product result (.product latentType (.real .nonneg))) environment))
      (.product result (.product latentType (.real .nonneg)))
      (.bind
        (proposal.rename (Ch.Syntax.Binding.Renaming.lift
          (Ch.Syntax.Binding.Renaming.weaken (.product ty (.product latent (.real .nonneg))))))
        (.bind
          ((estimator.rename (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken
              (.product ty (.product latent (.real .nonneg)))))).rename
            (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken ty)))
          (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  (proposalMeaning.rename _ _).bind
    (pmmhDrawFirstOrder (result := result) (latentType := latentType) environment estimatorMeaning)

/-- The PMMH proposal is safe everywhere when its proposal and its estimator
are. Its returns are pure values. -/
@[trust_claim] theorem pmmhProposalFirstOrder
    (environment : Ch.Carrier.Space.FirstOrderContext context) {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.product latentType (.real .nonneg)) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons
        (.product result (.product latentType (.real .nonneg))) environment)
      (.product result (.product latentType (.real .nonneg)))
      (Ch.Syntax.Core.Code.pmmhProposal proposal estimator) :=
  (FirstOrderInterpretation.ret (o := result)
      (Ch.Syntax.Core.Code.pmmhPoint_pure (context := context) result.total latentType.total)).bind
    (pmmhProposalRest (result := result) (latentType := latentType) environment proposalMeaning
      estimatorMeaning)

/-- The PMMH proposal read first-order from its parts' readings has the
extended proposal of their sections. -/
@[trust_claim] theorem pmmhProposal_delivers {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.product latentType (.real .nonneg)) estimator)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context)
    (point : (ty% ty × latent × ℝ≥0).denote Ch.Carrier.Base.base) :
    (pmmhProposalFirstOrder environment (result := result) (latentType := latentType)
          proposalMeaning estimatorMeaning).kernel
        (point, input) =
      extendedProposal (sectionAt proposalMeaning.kernel input)
        (sectionAt estimatorMeaning.kernel input)
        (sectionAtFinite (FirstOrderInterpretation.kernel_isSFinite estimatorMeaning) input)
        point := by
  let above := Ch.Carrier.Space.FirstOrderContext.cons result
    (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.product latentType (.real .nonneg)))
      environment)
  rw [extendedProposal_apply]
  have pointReading : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons
        (.product result (.product latentType (.real .nonneg))) environment)
      result (.ret (.fst (.var .head))) :=
    FirstOrderInterpretation.ret
      (Ch.Syntax.Core.Code.pmmhPoint_pure (context := context) result.total latentType.total)
  have atPoint := FirstOrderInterpretation.kernel_ret_eval
    (Ch.Syntax.Core.Code.pmmhPoint_pure (context := context) result.total latentType.total)
    pointReading (point, input)
  simp only [phrase_eval, Ch.Syntax.Core.Var.get] at atPoint
  refine (FirstOrderInterpretation.kernel_bind_point result (pmmhProposalFirstOrder environment
      (result := result) (latentType := latentType) proposalMeaning estimatorMeaning) pointReading
      (pmmhProposalRest (result := result) (latentType := latentType) environment proposalMeaning
        estimatorMeaning)
      (value := point.1) atPoint).trans
    ?_
  rw [FirstOrderInterpretation.kernel_bind_apply result _
      (pmmhDrawFirstOrder (result := result) (latentType := latentType) environment
        estimatorMeaning),
    FirstOrderInterpretation.kernel_rename_apply _ proposalMeaning,
    Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken,
    Measure.semiproduct]
  refine congrArg (Measure.bind _) (Kernel.ext fun proposed => ?_)
  have pairMeasurable : MeasurableMap
      (Ch.Syntax.FirstOrder.product latentType (.real .nonneg)).space
      (Ch.Syntax.FirstOrder.product result (.product latentType (.real .nonneg))).space (fun draw =>
        Ch.Syntax.Core.Phrase.eval Ch.Carrier.Base.base _
          (Ch.Syntax.Core.Code.pmmhPair_pure
            (context := ty :: .product ty (.product latent (.real .nonneg)) :: context) result.total
            latentType.total)
          (draw, proposed, point.1, point, input)) :=
    MeasurableMap.comp (pmmhPair_measurable above result latentType)
      (Space.pair_measurable
        (MeasurableMap.identity (Ch.Syntax.FirstOrder.product latentType (.real .nonneg)).space)
        (MeasurableMap.constant (Ch.Syntax.FirstOrder.product latentType (.real .nonneg)).space _
          ((proposed, (point.1, (point, input))) : Ch.Syntax.Core.Env Ch.Carrier.Base.base
            (ty :: ty :: .product ty (.product latent (.real .nonneg)) :: context))))
  rw [Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_ret (.product latentType (.real .nonneg))
      (Ch.Syntax.Core.Code.pmmhPair_pure
        (context := ty :: .product ty (.product latent (.real .nonneg)) :: context) result.total
        latentType.total)
      _
      (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.pmmhPair_pure
        (context := ty :: .product ty (.product latent (.real .nonneg)) :: context) result.total
        latentType.total))
      _ pairMeasurable).trans
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply _
      (estimatorMeaning.rename
        (Ch.Syntax.Binding.Renaming.lift
          (Ch.Syntax.Binding.Renaming.weaken (.product ty (.product latent (.real .nonneg)))))
        above),
    FirstOrderInterpretation.kernel_rename_apply _ estimatorMeaning,
    Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken,
    Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken,
    Kernel.attach_apply]
  simp only [phrase_eval, Ch.Syntax.Core.Var.get] <;> rfl

/-- One PMMH step is safe everywhere when its proposal and its estimator are.
The carried weight is pure. -/
@[trust_claim] theorem pmmhStepFirstOrder (environment : Ch.Carrier.Space.FirstOrderContext context)
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.product latentType (.real .nonneg)) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons
        (.product result (.product latentType (.real .nonneg))) environment)
      (.product result (.product latentType (.real .nonneg)))
      (Ch.Syntax.Core.Code.pmmhStep proposal estimator) :=
  MCMC.Chain.mhStepFirstOrder environment
    (result := .product result (.product latentType (.real .nonneg)))
    (pmmhProposalFirstOrder environment (result := result) (latentType := latentType)
      proposalMeaning estimatorMeaning)
    (Ch.Meaning.Safe.of_pure (Ch.Syntax.Core.Code.pmmhWeight_pure result.total latentType.total)
      (region := _))

/-- One PMMH step read first-order from its parts' readings has the
pseudo-marginal kernel of their sections. -/
@[trust_claim] theorem pmmhStep_delivers {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.product latentType (.real .nonneg)) estimator)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context)
    (point : (ty% ty × latent × ℝ≥0).denote Ch.Carrier.Base.base) :
    (pmmhStepFirstOrder environment (result := result) (latentType := latentType) proposalMeaning
          estimatorMeaning).kernel
        (point, input) =
      pseudoMarginalKernel (sectionAt proposalMeaning.kernel input)
        (sectionAtFinite (FirstOrderInterpretation.kernel_isSFinite proposalMeaning) input)
        (sectionAt estimatorMeaning.kernel input)
        (sectionAtFinite (FirstOrderInterpretation.kernel_isSFinite estimatorMeaning) input)
        (fun point => point.2.2) (joinedWeight_measurable _ _) point := by
  refine (MCMC.Chain.mhStep_delivers (environment := environment)
      (result := .product result (.product latentType (.real .nonneg)))
      (proposal := Ch.Syntax.Core.Code.pmmhProposal proposal estimator)
      (weight := .widen (e := .all) rfl (.snd (.snd (.var .head))))
      (pmmhProposalFirstOrder environment (result := result) (latentType := latentType)
        proposalMeaning estimatorMeaning)
      (Ch.Meaning.Safe.of_pure (Ch.Syntax.Core.Code.pmmhWeight_pure result.total latentType.total)
        (region := _))
      (pmmhWeight_measurable environment result latentType) input point).trans
    ?_
  refine congrArg (fun kernel : Kernel _ _ => kernel point)
    (mhKernel_congr ?_ _ _
      (by simp only [phrase_eval, Ch.Syntax.Core.Var.get, Ch.Syntax.Core.UnaryOp.eval] <;> rfl) _ _)
  exact Kernel.ext fun state =>
    (sectionAt_apply _ input state).trans (pmmhProposal_delivers (environment := environment)
      (result := result) (latentType := latentType) proposalMeaning estimatorMeaning input state)

end FirstOrderSteps

end RePPL.Inference.SMC.Particle.Program

namespace RePPL.Ch

end RePPL.Ch

namespace RePPL.Inference.SMC.Particle.Program

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Inference.SMC.Forms.PseudoMarginal Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {ty latent : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {latentType : FirstOrder latent}

/-! ### Density estimates and `UnbiasedDensity` -/

/-- A density estimate request is satisfied exactly when `UnbiasedDensity`
holds of the target, the reference and the delivered kernel. -/
@[trust_claim] theorem _root_.RePPL.Inference.SMC.Forms.PseudoMarginal.UnbiasedDensity.iff_sat
    {β : Type} {target : Space β} {delivery : Core.Request.Interface (α → β → ENNReal)}
    {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel (Space.product source target) nonnegativeBorel)}
    {law : Kernel source target}
    {estimator : Kernel (Space.product source target) nonnegativeBorel} :
    Core.Request.Sat
        (Core.Guarantee.qualify (Exact.Requests.densityRequest delivery reference) interface
          Weighted.Estimate.unbiasedDensity)
        law estimator ↔ UnbiasedDensity law reference estimator :=
  Iff.rfl

/-- A density estimate answer's satisfaction, read at a first-order reading of
its program and at its exhibit's reading. -/
@[trust_claim] theorem _root_.RePPL.Inference.SMC.Forms.PseudoMarginal.UnbiasedDensity.ofAnswer
    {encoding : Exact.Encoded.Encoding source environment} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (estimate : Weighted.Estimate.ChurchDensityEstimateAnswer source environment result
      grade program reference encoding)
    (programMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (estimatorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) estimate.exhibit) :
    UnbiasedDensity (encoding.read programMeaning.kernel) reference
      ((Exact.Encoded.Encoding.extend result (inner := encoding)).read
        (estimatorMeaning.kernel)) := by
  obtain ⟨_, satisfied, delivered, delivers⟩ := Exact.Plan.law_holds_target estimate
  rw [Exact.Plan.law_target_reading estimate programMeaning] at satisfied
  subst delivers
  exact satisfied

/-- An estimator interpretation unbiased for a program's density answers the
density estimate request, with the estimator as its exhibit. -/
@[macro_inline, trust_claim] def
    _root_.RePPL.Inference.SMC.Forms.PseudoMarginal.UnbiasedDensity.toAnswer
    {encoding : Exact.Encoded.Encoding source environment} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (programMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (estimatorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) estimator)
    (unbiased : UnbiasedDensity (encoding.read programMeaning.kernel) reference
      ((Exact.Encoded.Encoding.extend result (inner := encoding)).read
        (estimatorMeaning.kernel))) :
    Weighted.Estimate.ChurchDensityEstimateAnswer source environment result grade program
      reference encoding where
  exhibit := estimator
  holds := Exact.Plan.law_view_of programMeaning ⟨_, unbiased, ⟨estimatorMeaning, rfl⟩⟩

/-- A population invariant for an inner kernel at every parameter and point,
read at its mean weight, is unbiased for the scored model's density against the
prior, when that density is the inner kernel's mass. The kernels are joint in
the parameter and the point, as a density estimate delivers them. -/
@[trust_claim] theorem _root_.RePPL.Inference.SMC.Forms.PseudoMarginal.UnbiasedDensity.ofPopulation
    {β γ : Type} {target : Space β} {latentSpace : Space γ} {scored prior : Kernel source target}
    {estimator : Kernel (Space.product source target) nonnegativeBorel} {ι : Type} (lanes : Lanes ι)
    (inner : Kernel (Space.product source target) latentSpace)
    (population : Kernel (Space.product source target) (populationSpace ι latentSpace))
    (populationFinite : Kernel.IsSFinite population)
    (invariant : ∀ pair, EmpiricalInvariant lanes (inner pair) (population pair))
    (reads : estimator =
      readEstimate population populationFinite (fun draw => meanWeight lanes draw.2)
        (MeasurableMap.comp (meanWeight_measurable lanes latentSpace)
          (Space.second_measurable (Space.product source target) (populationSpace ι latentSpace))))
    (weighted : ∀ parameter,
      scored parameter = (prior parameter).withDensity fun point =>
        inner (parameter, point) Set.univ) : UnbiasedDensity scored prior estimator := by
  have unbiased := population_unbiased lanes populationFinite invariant
  rw [← reads] at unbiased
  exact ⟨fun parameter point => inner (parameter, point) Set.univ,
    ⟨unbiased.mean_measurable, weighted⟩, unbiased⟩

/-! ### The pseudo-marginal plan -/

/-- A density estimate answer's exhibit has a first-order interpretation: the
one its delivered kernel is read from. -/
@[trust_claim] theorem _root_.RePPL.Inference.Weighted.Estimate.ChurchDensityEstimateAnswer.meaning
    {encoding : Exact.Encoded.Encoding source environment} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (estimate : Weighted.Estimate.ChurchDensityEstimateAnswer source environment result
      grade program reference encoding) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) estimate.exhibit :=
  let ⟨_, _, _, _, delivered, _⟩ := estimate.holds
  delivered

/-- The pseudo-marginal chain answers the chain request for a normalized model.
The interpretations and the premises only prove the answer. The exhibit is the
chain's Church code, with the density estimate's exhibit as its estimator. -/
@[macro_inline, trust_claim] def pseudoMarginalAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure ty} {prior : context ⊢ Prob ty} {proposal : (context, ty) ⊢ Prob ty}
    {initial : context ⊢ Prob (ty × ℝ≥0)}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk scored)))
    (scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      scored)
    (mass : Exact.Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
    (priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      prior)
    (proposalInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((priorInterpretation.kernel.precomp encode measurable) parameter)
        (Exact.Weighting.sectionAt proposalInterpretation.kernel (encode parameter))
        (Exact.Weighting.sectionAtFinite
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite proposalInterpretation)
          (encode parameter)))
    (estimate : Weighted.Estimate.ChurchDensityEstimateAnswer source environment result
      .sfin scored (priorInterpretation.kernel.precomp encode measurable)
      (Exact.Encoded.Encoding.ofPair encode measurable))
    (initialInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) initial)
    (approaches : ApproachesTarget
      ((pseudoMarginalChain (environment := environment) (result := result) initial proposal
          estimate.exhibit).denoteKernel
        initialInterpretation
        (pseudoMarginalStepFirstOrder environment proposalInterpretation estimate.meaning) encode
        measurable)
      fun parameter =>
        extendedTarget ((priorInterpretation.kernel.precomp encode measurable) parameter)
          (Exact.Weighting.sectionAt estimate.meaning.kernel (encode parameter))
          (Exact.Weighting.sectionAtFinite
            (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite estimate.meaning)
            (encode parameter))
          Prod.snd) :
    ChurchChainAnswer source environment result encode measurable
      (.promote (Code.normalizeOk scored)) where
  exhibit := pseudoMarginalChain initial proposal estimate.exhibit
  holds := by
    apply Exact.Plan.law_view_of model
    refine ⟨(pseudoMarginalChain (environment := environment) (result := result) initial proposal
          estimate.exhibit).denoteKernel
        initialInterpretation
        (pseudoMarginalStepFirstOrder environment proposalInterpretation estimate.meaning) encode
        measurable,
      ⟨model.kernel.precomp encode measurable,
        ⟨rfl, fun parameter => model.kernel_isProbability (encode parameter)⟩, ?_⟩,
      ⟨initialInterpretation,
        pseudoMarginalStepFirstOrder environment proposalInterpretation estimate.meaning, rfl⟩⟩
    exact pseudoMarginal_converges_delivers encode measurable model scoredInterpretation mass
      priorInterpretation proposalInterpretation reversible estimate.meaning
      (UnbiasedDensity.ofAnswer estimate scoredInterpretation estimate.meaning)
      initialInterpretation approaches

/-- Pseudo-marginal Metropolis–Hastings, as a plan. It answers the chain request
for `normalize scored`. Its premises are:
- the normalized and scored interpretations and the scored mass;
- the prior's interpretation;
- the proposal's interpretation, in detailed balance with the prior at every
  parameter;
- a density estimate of the scored model against the prior's law, whose
  exhibit is the chain's estimator;
- the initial program's interpretation;
- that from every start state the chain's states approach the normalized
  extended target.

The chain's step is `Code.mhStep` on the pair, weighted by the carried
estimate, and its invariance is `pseudoMarginalKernel_invariant`. The
`pseudoMarginal` template's flux step is a different program: its flux reads
the prior's and the proposal's densities, which this plan does not ask for. -/
@[trust_claim] def pseudoMarginalPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (scored : context ⊢ Measure ty)
    (prior : context ⊢ Prob ty) (proposal : (context, ty) ⊢ Prob ty)
    (initial : context ⊢ Prob (ty × ℝ≥0)) :
    Refinement (ChurchChainAnswer source environment result encode measurable
      (.promote (Code.normalizeOk scored))) :=
  Refinement.dependent (Meaning.Safe (.promote (Code.normalizeOk scored)) Set.univ)
    fun modelDomain =>
      let model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          (.promote (Code.normalizeOk scored)) := ⟨modelDomain⟩
      Refinement.dependent (Meaning.Safe scored Set.univ) fun scoredDomain =>
        let scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
            result scored := ⟨scoredDomain⟩
        Refinement.dependent
          (Exact.Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
          fun mass =>
            Refinement.dependent (Meaning.Safe prior Set.univ) fun priorDomain =>
              let priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
                  result prior := ⟨priorDomain⟩
              Refinement.dependent (Meaning.Safe proposal Set.univ) fun proposalDomain =>
                let proposalInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
                    (FirstOrderContext.cons result environment) result proposal := ⟨proposalDomain⟩
                Refinement.dependent
                  (∀ parameter,
                    DetailedBalance
                      ((priorInterpretation.kernel.precomp encode measurable) parameter)
                      (Exact.Weighting.sectionAt proposalInterpretation.kernel
                        (encode parameter))
                      (Exact.Weighting.sectionAtFinite
                        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite
                          proposalInterpretation)
                        (encode parameter)))
                  fun reversible =>
                    Refinement.dependent
                      (Weighted.Estimate.ChurchDensityEstimateAnswer source environment
                        result .sfin scored (priorInterpretation.kernel.precomp encode measurable)
                        (Exact.Encoded.Encoding.ofPair encode measurable))
                      fun estimate =>
                        Refinement.dependent (Meaning.Safe initial Set.univ) fun initialDomain =>
                          let initialInterpretation :
                              Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
                                  (.product result (.real .nonneg)) initial := ⟨initialDomain⟩
                          Refinement.dependent
                            (ApproachesTarget
                              ((pseudoMarginalChain (environment := environment) (result := result)
                                  initial proposal estimate.exhibit).denoteKernel
                                initialInterpretation
                                (pseudoMarginalStepFirstOrder environment proposalInterpretation
                                  estimate.meaning)
                                encode measurable)
                              fun parameter =>
                                extendedTarget
                                  ((priorInterpretation.kernel.precomp encode measurable) parameter)
                                  (Exact.Weighting.sectionAt estimate.meaning.kernel
                                    (encode parameter))
                                  (Exact.Weighting.sectionAtFinite
                                    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite
                                      estimate.meaning)
                                    (encode parameter))
                                  Prod.snd)
                            fun approaches =>
                              Refinement.solved (pseudoMarginalAnswer source environment result
                                encode measurable model scoredInterpretation mass
                                priorInterpretation proposalInterpretation reversible estimate
                                initialInterpretation approaches)

/-! ### The joint form -/

/-- The PMMH chain as Church code. Its state is a parameter and the weighted
draw carried with it, and it returns the parameter and the drawn value. -/
@[trust_claim] def pmmhChain (initial : context ⊢ Prob (ty × latent × ℝ≥0))
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)) :
    Exact.Presentation.ChurchChain environment (.product result latentType) where
  state := .product ty (.product latent (.real .nonneg))
  stateType := .product result (.product latentType (.real .nonneg))
  initial := initial
  step := Code.pmmhStep proposal estimator
  ret :=
    ⟨ch% state ⊢ (state.1, state.2.1),
      ⟨_,
        ValueMeasurable.pair
          (ValueMeasurable.fst (leftType := result)
            (rightType := .product latentType (.real .nonneg)) (ValueMeasurable.var _ .head))
          (ValueMeasurable.fst (leftType := latentType) (rightType := (.real .nonneg))
            (ValueMeasurable.snd (leftType := result)
              (rightType := .product latentType (.real .nonneg)) (ValueMeasurable.var _ .head)))⟩⟩

/-- The PMMH chain's step at a parameter is Probability's pseudo-marginal kernel for
the sections at the encoded parameter. -/
@[trust_claim] theorem pmmhChain_stepAt (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    {initial : context ⊢ Prob (ty × latent × ℝ≥0)}
    (initialInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.product latentType (.real .nonneg))) initial)
    (proposalInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.product latentType (.real .nonneg)) estimator)
    (parameter : α) :
    ((pmmhChain (environment := environment) (result := result) (latentType := latentType) initial
            proposal estimator).denoteKernel
          initialInterpretation
          (pmmhStepFirstOrder environment (result := result) (latentType := latentType)
            proposalInterpretation estimatorInterpretation)
          encode measurable).presented.stepAt
        parameter =
      pseudoMarginalKernel
        (Exact.Weighting.sectionAt proposalInterpretation.kernel (encode parameter))
        (Exact.Weighting.sectionAtFinite proposalInterpretation.kernel_isSFinite
          (encode parameter))
        (Exact.Weighting.sectionAt estimatorInterpretation.kernel (encode parameter))
        (Exact.Weighting.sectionAtFinite estimatorInterpretation.kernel_isSFinite
          (encode parameter))
        (fun point => point.2.2) (joinedWeight_measurable _ _) :=
  Kernel.ext fun state =>
    pmmhStep_delivers (environment := environment) (result := result) (latentType := latentType)
      proposalInterpretation estimatorInterpretation (encode parameter) state

/-- At every parameter, the scored model is the prior joined with an inner
kernel, and the estimator's draws are properly weighted for that kernel. -/
@[trust_claim] structure ProperlyWeightedInner {β γ : Type} {thetaSpace : Space β} {latentSpace : Space γ}
    (scored : Kernel source (Space.product thetaSpace latentSpace))
    (prior : Kernel source thetaSpace)
    (estimator : α → Kernel thetaSpace (Space.product latentSpace nonnegativeBorel)) : Type where
  inner : α → Kernel thetaSpace latentSpace
  innerFinite : ∀ parameter, Kernel.IsSFinite (inner parameter)
  properlyWeighted : ∀ parameter point, ProperlyWeighted (inner parameter point) (estimator parameter point)
  joined : ∀ parameter,
    scored parameter = (prior parameter).semiproduct (inner parameter) (innerFinite parameter)

/-- The PMMH chain presents the normalized model. At each parameter the
normalized extended target is invariant for the step, and its law at the
parameter and the drawn value is the normalized model, because the estimator's
draws are properly weighted for the inner kernel. A chain whose states approach
it then converges. -/
@[trust_claim] theorem pmmh_converges (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure (ty × latent)} {prior : context ⊢ Prob ty}
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    {initial : context ⊢ Prob (ty × latent × ℝ≥0)}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result latentType) (.promote (Code.normalizeOk scored)))
    (scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result latentType) scored)
    (mass : Exact.Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
    (priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      prior)
    (proposalInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((priorInterpretation.kernel.precomp encode measurable) parameter)
        (Exact.Weighting.sectionAt proposalInterpretation.kernel (encode parameter))
        (Exact.Weighting.sectionAtFinite proposalInterpretation.kernel_isSFinite
          (encode parameter)))
    (estimatorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.product latentType (.real .nonneg)) estimator)
    (properlyWeighted : ProperlyWeightedInner
      (scoredInterpretation.kernel.precomp encode measurable)
      (priorInterpretation.kernel.precomp encode measurable) fun parameter =>
        (Exact.Weighting.sectionAt estimatorInterpretation.kernel (encode parameter)))
    (initialInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.product latentType (.real .nonneg))) initial)
    (approaches : ApproachesTarget
      ((pmmhChain (environment := environment) (result := result) (latentType := latentType) initial
          proposal estimator).denoteKernel
        initialInterpretation
        (pmmhStepFirstOrder environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation)
        encode measurable)
      fun parameter =>
        extendedTarget ((priorInterpretation.kernel.precomp encode measurable) parameter)
          (Exact.Weighting.sectionAt estimatorInterpretation.kernel (encode parameter))
          (Exact.Weighting.sectionAtFinite estimatorInterpretation.kernel_isSFinite
            (encode parameter))
          (fun point => point.2.2)) :
    PresentedInvariantConvergent (model.kernel.precomp encode measurable)
      ((pmmhChain (environment := environment) (result := result) (latentType := latentType) initial
          proposal estimator).denoteKernel
        initialInterpretation
        (pmmhStepFirstOrder environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation)
        encode measurable).presented := by
  let estimatorAt := fun parameter =>
    Exact.Weighting.sectionAt estimatorInterpretation.kernel (encode parameter)
  let estimatorFinite := fun parameter =>
    Exact.Weighting.sectionAtFinite estimatorInterpretation.kernel_isSFinite (encode parameter)
  let target := fun parameter =>
    extendedTarget ((priorInterpretation.kernel.precomp encode measurable) parameter)
      (estimatorAt parameter) (estimatorFinite parameter) (fun point => point.2.2)
  have marginal : ∀ parameter,
      (target parameter).map (fun point => (point.1, point.2.1)) (joinedValue_measurable _ _) =
        (scoredInterpretation.kernel.precomp encode measurable) parameter := fun parameter =>
          (pseudo_marginal_joint (properlyWeighted.innerFinite parameter)
              (estimatorFinite parameter) (properlyWeighted.properlyWeighted parameter)).trans
            (properlyWeighted.joined parameter).symm
  have total : ∀ parameter,
      target parameter Set.univ = ENNReal.finite (mass.mass parameter) := fun parameter => by
    have image := Measure.map_apply (target parameter) (fun point => (point.1, point.2.1))
      (joinedValue_measurable _ _) (Space.univ _)
    rw [Set.preimage_univ] at image
    exact image.symm.trans ((congrArg (fun measure => measure Set.univ) (marginal parameter)).trans
      (mass.total parameter))
  have normalizable : ∀ parameter, Measure.IsNormalizable (target parameter) := fun parameter =>
    Measure.IsNormalizable.of_finite_mass (total parameter) (mass.positive parameter)
  have invariant : ∀ parameter,
      KernelInvariant (Measure.normalize (target parameter) (normalizable parameter))
        (pseudoMarginalKernel
          (Exact.Weighting.sectionAt proposalInterpretation.kernel (encode parameter))
          (Exact.Weighting.sectionAtFinite proposalInterpretation.kernel_isSFinite
            (encode parameter))
          (estimatorAt parameter) (estimatorFinite parameter) (fun point => point.2.2)
          (joinedWeight_measurable _ _)) := fun parameter => by
    rw [Measure.normalize_eq_of_total_eq _ _ (total parameter)]
    exact kernel_invariant_smul _
      (pseudoMarginalKernel_invariant (fun _ => proposalInterpretation.kernel_isProbability _)
        (reversible parameter) (fun _ => estimatorInterpretation.kernel_isProbability _)
        (joinedWeight_measurable _ _))
  have stationary : ∀ parameter,
      KernelInvariant (Measure.normalize (target parameter) (normalizable parameter))
        (((pmmhChain (environment := environment) (result := result) (latentType := latentType)
              initial proposal estimator).denoteKernel
            initialInterpretation
            (pmmhStepFirstOrder environment (result := result) (latentType := latentType)
              proposalInterpretation estimatorInterpretation)
            encode measurable).presented.stepAt
          parameter) := fun parameter =>
            (pmmhChain_stepAt (result := result) (latentType := latentType) encode
              measurable
              initialInterpretation
              proposalInterpretation estimatorInterpretation parameter).symm ▸ invariant parameter
  refine projected_chain_converges _ _
    (fun parameter =>
      ⟨Measure.normalize (target parameter) (normalizable parameter),
        Measure.normalize_isProbability _ _⟩)
    stationary ?_ fun parameter start =>
      approaches parameter start _ _
        (Measure.normalize_eq_of_total_eq _ (normalizable parameter) (total parameter))
  intro parameter
  rw [Exact.Forms.MonteCarlo.normalized_precomp_kernel encode measurable model
      scoredInterpretation mass parameter]
  refine Eq.trans ?_
    ((Measure.normalize_map _ (normalizable parameter) (fun point => (point.1, point.2.1))
        (joinedValue_measurable _ _)).symm.trans
      ?_)
  · show Measure.map _ _ _ = _
    exact Measure.map_congr_function _ _ _ (funext fun state => by
      show Phrase.eval base (Val.pair (Val.fst (Val.var .head)) (Val.fst (Val.snd (Val.var .head))))
          _ _ = _
      simp only [phrase_eval, Var.get])
  exact Measure.normalize_congr (marginal parameter) _ _

/-- The PMMH chain answers the chain request for a normalized joint model. The
interpretations and the premises only prove the answer, and the exhibit is the
chain's Church code. -/
@[macro_inline, trust_claim] def pmmhAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (latentType : FirstOrder latent) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure (ty × latent)} {prior : context ⊢ Prob ty}
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    {initial : context ⊢ Prob (ty × latent × ℝ≥0)}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result latentType) (.promote (Code.normalizeOk scored)))
    (scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result latentType) scored)
    (mass : Exact.Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
    (priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      prior)
    (proposalInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((priorInterpretation.kernel.precomp encode measurable) parameter)
        (Exact.Weighting.sectionAt proposalInterpretation.kernel (encode parameter))
        (Exact.Weighting.sectionAtFinite proposalInterpretation.kernel_isSFinite
          (encode parameter)))
    (estimatorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.product latentType (.real .nonneg)) estimator)
    (properlyWeighted : ProperlyWeightedInner
      (scoredInterpretation.kernel.precomp encode measurable)
      (priorInterpretation.kernel.precomp encode measurable) fun parameter =>
        (Exact.Weighting.sectionAt estimatorInterpretation.kernel (encode parameter)))
    (initialInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.product latentType (.real .nonneg))) initial)
    (approaches : ApproachesTarget
      ((pmmhChain (environment := environment) (result := result) (latentType := latentType) initial
          proposal estimator).denoteKernel
        initialInterpretation
        (pmmhStepFirstOrder environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation)
        encode measurable)
      fun parameter =>
        extendedTarget ((priorInterpretation.kernel.precomp encode measurable) parameter)
          (Exact.Weighting.sectionAt estimatorInterpretation.kernel (encode parameter))
          (Exact.Weighting.sectionAtFinite estimatorInterpretation.kernel_isSFinite
            (encode parameter))
          (fun point => point.2.2)) :
    ChurchChainAnswer source environment (.product result latentType) encode measurable
      (.promote (Code.normalizeOk scored)) where
  exhibit := pmmhChain (environment := environment) (result := result) (latentType := latentType)
    initial proposal estimator
  holds := by
    apply Exact.Plan.law_view_of (source := source) (environment := environment)
      (result := .product result latentType) (encode := encode) (measurable := measurable)
      (request := Exact.Presentation.churchChainRequest source environment
        (.product result latentType) encode measurable)
      (exhibit := pmmhChain (environment := environment) (result := result)
        (latentType := latentType) initial proposal estimator)
      model
    refine ⟨(pmmhChain (environment := environment) (result := result) (latentType := latentType)
          initial proposal estimator).denoteKernel
        initialInterpretation
        (pmmhStepFirstOrder environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation)
        encode measurable,
      ⟨model.kernel.precomp encode measurable,
        ⟨rfl, fun parameter => model.kernel_isProbability (encode parameter)⟩, ?_⟩,
      ⟨initialInterpretation,
        pmmhStepFirstOrder environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation,
        rfl⟩⟩
    exact pmmh_converges (result := result) (latentType := latentType) encode measurable model
      scoredInterpretation mass priorInterpretation proposalInterpretation reversible
      estimatorInterpretation properlyWeighted initialInterpretation approaches

/-- Particle marginal Metropolis–Hastings on the joint model, as a plan. It
answers the chain request for `normalize scored`. Its premises are
`pseudoMarginalPlan`'s, except that the estimator draws weighted latent values,
and in place of an unbiased density:
- the scored model is the prior joined with an inner kernel, and the
  estimator's draws are properly weighted for it (`ProperlyWeightedInner`). -/
@[trust_claim] def pmmhPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (latentType : FirstOrder latent) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure (ty × latent)) (prior : context ⊢ Prob ty)
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0))
    (initial : context ⊢ Prob (ty × latent × ℝ≥0)) :
    Refinement (ChurchChainAnswer source environment (.product result latentType) encode measurable
      (.promote (Code.normalizeOk scored))) :=
  Refinement.dependent (Meaning.Safe (.promote (Code.normalizeOk scored)) Set.univ)
    fun modelDomain =>
      let model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
          (.product result latentType) (.promote (Code.normalizeOk scored)) := ⟨modelDomain⟩
      Refinement.dependent (Meaning.Safe scored Set.univ) fun scoredDomain =>
        let scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
            (.product result latentType) scored := ⟨scoredDomain⟩
        Refinement.dependent
          (Exact.Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
          fun mass =>
            Refinement.dependent (Meaning.Safe prior Set.univ) fun priorDomain =>
              let priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
                  result prior := ⟨priorDomain⟩
              Refinement.dependent (Meaning.Safe proposal Set.univ) fun proposalDomain =>
                let proposalInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
                    (FirstOrderContext.cons result environment) result proposal := ⟨proposalDomain⟩
                Refinement.dependent
                  (∀ parameter,
                    DetailedBalance
                      ((priorInterpretation.kernel.precomp encode measurable) parameter)
                      (Exact.Weighting.sectionAt proposalInterpretation.kernel
                        (encode parameter))
                      (Exact.Weighting.sectionAtFinite proposalInterpretation.kernel_isSFinite
                        (encode parameter)))
                  fun reversible =>
                    Refinement.dependent (Meaning.Safe estimator Set.univ) fun estimatorDomain =>
                      let estimatorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
                          (FirstOrderContext.cons result environment)
                          (.product latentType (.real .nonneg)) estimator := ⟨estimatorDomain⟩
                      Refinement.dependent
                        (ProperlyWeightedInner
                          (scoredInterpretation.kernel.precomp encode measurable)
                          (priorInterpretation.kernel.precomp encode measurable) fun parameter =>
                            (Exact.Weighting.sectionAt estimatorInterpretation.kernel
                              (encode parameter)))
                        fun properlyWeighted =>
                          Refinement.dependent (Meaning.Safe initial Set.univ) fun initialDomain =>
                            let initialInterpretation :
                                Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
                                    (.product result (.product latentType (.real .nonneg)))
                                    initial := ⟨initialDomain⟩
                            Refinement.dependent
                              (ApproachesTarget
                                ((pmmhChain (environment := environment) (result := result)
                                    (latentType := latentType) initial proposal
                                    estimator).denoteKernel
                                  initialInterpretation
                                  (pmmhStepFirstOrder environment (result := result)
                                    (latentType := latentType) proposalInterpretation
                                    estimatorInterpretation)
                                  encode measurable)
                                fun parameter =>
                                  extendedTarget
                                    ((priorInterpretation.kernel.precomp encode measurable)
                                      parameter)
                                    (Exact.Weighting.sectionAt estimatorInterpretation.kernel
                                      (encode parameter))
                                    (Exact.Weighting.sectionAtFinite
                                      estimatorInterpretation.kernel_isSFinite (encode parameter))
                                    (fun point => point.2.2))
                              fun approaches =>
                                Refinement.solved (pmmhAnswer source environment result latentType
                                  encode measurable model scoredInterpretation mass
                                  priorInterpretation proposalInterpretation reversible
                                  estimatorInterpretation properlyWeighted initialInterpretation
                                  approaches)

end RePPL.Inference.SMC.Particle.Program
