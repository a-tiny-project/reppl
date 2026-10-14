import RePPL.Ag.Continuous.PseudoMarginal
import RePPL.Ag.Continuous.Estimate
import Problib.Inference.ParticleMCMC
import RePPL.Ch.TypeNotation
import Trust.Claim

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
the weight (`Code.pmmhStep`). The step's law is Problib's
`pseudoMarginalKernel` with the carried weight as the estimate
(`pmmhStep_law`). `pmmhPlan` answers the chain request for a model that is the
prior joined with an inner kernel, when the estimator's draws are properly
weighted for that kernel (`ProperlyWeightedInner`). The extended target's law at
`(θ, x)` is then the model (`pseudo_marginal_joint`). -/

set_option autoImplicit false

namespace RePPL.Ch

/-- Propose a parameter from the state's parameter, draw a weighted value at the
proposal, and pair them. -/
@[trust_claim] def Code.pmmhProposal {context : Ctx} {ty latent : Ty}
    (proposal : (context, ty) ⊢ Prob ty)
    (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)) :
    (context, ty × latent × ℝ≥0) ⊢ Prob (ty × latent × ℝ≥0) :=
  .bind (.ret (.fst (.var .head)))
    (.bind (proposal.rename (Renaming.lift (Renaming.weaken (.product ty (.product latent
      .nnreal)))))
      (.bind ((estimator.rename
            (Renaming.lift (Renaming.weaken (.product ty (.product latent .nnreal))))).rename
          (Renaming.lift (Renaming.weaken ty)))
        (.ret (.pair (.var (.tail .head)) (.var .head)))))

/-- One PMMH step: the Metropolis step on the state, weighted by the weight of
the draw it carries. -/
@[trust_claim] def Code.pmmhStep {context : Ctx} {ty latent : Ty}
    (proposal : (context, ty) ⊢ Prob ty)
    (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)) :
    (context, ty × latent × ℝ≥0) ⊢ Prob (ty × latent × ℝ≥0) :=
  Code.mhStep (Code.pmmhProposal proposal estimator) (.nnrealToReal (.snd (.snd (.var .head))))

/-- The proposed parameter and its draw, paired beneath their binders. -/
@[trust_claim] theorem Code.pmmhPair_pure {context : Ctx} {ty latent : Ty} (total : ty.total = true)
    (latentTotal : latent.total = true) :
    Pure (.pair (.var (.tail .head)) (.var .head) :
      (context, ty, latent × ℝ≥0) ⊢ ty × latent × ℝ≥0) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Ty.total]

/-- The weight carried by the state, read as a real. -/
@[trust_claim] theorem Code.pmmhWeight_pure {context : Ctx} {ty latent : Ty} (total : ty.total = true)
    (latentTotal : latent.total = true) :
    Pure (.nnrealToReal (.snd (.snd (.var .head))) :
      (context, ty × latent × ℝ≥0) ⊢ ℝ) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Ty.total]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Inference

namespace Interpretation

@[trust_claim] theorem pmmhPair_measurable {context : Ctx} {ty latent : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (latentType : FirstOrder latent) :
    ValueMeasurable
      (FirstOrderContext.cons (.product latentType .nnreal)
        (FirstOrderContext.cons result environment))
      (.product result (.product latentType .nnreal)) (.pair (.var (.tail .head)) (.var .head))
      (Code.pmmhPair_pure result.total latentType.total) :=
  Space.pair_measurable (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)

@[trust_claim] theorem pmmhWeight_measurable {context : Ctx} {ty latent : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (latentType : FirstOrder latent) :
    ValueMeasurable
      (FirstOrderContext.cons (.product result (.product latentType .nnreal)) environment) .real
      (.nnrealToReal (.snd (.snd (.var .head))))
      (Code.pmmhWeight_pure result.total latentType.total) :=
  ValueMeasurable.nnrealToReal (ValueMeasurable.snd (leftType := latentType) (rightType := .nnreal)
    (ValueMeasurable.snd (leftType := result) (rightType := .product latentType .nnreal)
      (ValueMeasurable.var
        (FirstOrderContext.cons (.product result (.product latentType .nnreal)) environment)
        .head)))

/-- Interpret the PMMH proposal from the proposal and the estimator. -/
@[trust_claim] noncomputable def pmmhProposal {context : Ctx} {ty latent : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {latentType : FirstOrder latent} {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator) :
    Interpretation
      (FirstOrderContext.cons (.product result (.product latentType .nnreal)) environment)
      (.product result (.product latentType .nnreal)) (Code.pmmhProposal proposal estimator) :=
  let above := FirstOrderContext.cons result
    (FirstOrderContext.cons (.product result (.product latentType .nnreal)) environment)
  (ret _ (ValueMeasurable.fst (leftType := result) (rightType := .product latentType .nnreal)
      (ValueMeasurable.var
        (FirstOrderContext.cons (.product result (.product latentType .nnreal)) environment)
        .head))).bind
    ((proposalInterpretation.rename above _).bind
      (((estimatorInterpretation.rename above _).rename
          (FirstOrderContext.cons result above) _).bind
        (ret (pure := Code.pmmhPair_pure result.total latentType.total) _
          (pmmhPair_measurable above result latentType))))

/-- Interpret one PMMH step. -/
@[trust_claim] noncomputable def pmmhStep {context : Ctx} {ty latent : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {latentType : FirstOrder latent} {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator) :
    Interpretation
      (FirstOrderContext.cons (.product result (.product latentType .nnreal)) environment)
      (.product result (.product latentType .nnreal)) (Code.pmmhStep proposal estimator) :=
  mhStep environment (pmmhProposal environment (result := result) (latentType := latentType)
    proposalInterpretation estimatorInterpretation)
    (pmmhWeight_measurable environment result latentType)

/-- The weighted estimator as a kernel on parameters, at a fixed environment. -/
@[trust_claim] noncomputable def weightedSection {context : Ctx} {ty latent : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {latentType : FirstOrder latent}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator)
    (input : Env base context) : Kernel result.space (Space.product latentType.space weightSpace) :=
  estimatorInterpretation.meaning.kernel.precomp _
    (atEnvironment_measurable environment result input)

@[trust_claim] noncomputable def weightedSectionFinite {context : Ctx} {ty latent : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {latentType : FirstOrder latent}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator)
    (input : Env base context) :
    Kernel.IsSFinite (weightedSection environment (result := result) (latentType := latentType)
      estimatorInterpretation input) :=
  estimatorInterpretation.meaning.sfinite.precomp _
    (atEnvironment_measurable environment result input)

/-- The PMMH proposal's law at a state is Problib's extended proposal of the
two sections. -/
@[trust_claim] theorem pmmhProposal_law {context : Ctx} {ty latent : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {latentType : FirstOrder latent} {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator)
    (input : Env base context) (point : (ty% ty × latent × ℝ≥0).denote base) :
    (pmmhProposal environment (result := result) (latentType := latentType) proposalInterpretation
        estimatorInterpretation).meaning.kernel (point, input) =
      extendedProposal (proposalSection environment proposalInterpretation input)
        (weightedSection environment (result := result) (latentType := latentType)
          estimatorInterpretation input)
        (weightedSectionFinite environment (result := result) (latentType := latentType)
          estimatorInterpretation input) point := by
  rw [extendedProposal_apply, pmmhProposal, bind_meaning, ret_meaning, Meaning.ret_bind_apply,
    bind_meaning, Meaning.bind_apply, rename_apply, Renaming.eval_lift, Renaming.eval_weaken,
    Measure.semiproduct]
  refine congrArg (Measure.bind _) (Kernel.ext fun proposed => ?_)
  rw [Kernel.precomp_apply, bind_ret_apply, rename_apply, rename_apply, Renaming.eval_lift,
    Renaming.eval_weaken, Renaming.eval_lift, Renaming.eval_weaken, Kernel.attach_apply]
  · rfl
  · exact pmmhPair_measurable (FirstOrderContext.cons result
      (FirstOrderContext.cons (.product result (.product latentType .nnreal)) environment))
      result latentType
  · exact ValueMeasurable.fst (leftType := result) (rightType := .product latentType .nnreal)
      (ValueMeasurable.var _ .head)

/-- One PMMH step's law at a state is Problib's pseudo-marginal kernel for the
sections of the proposal and the estimator, with the carried weight as the
estimate. -/
@[trust_claim] theorem pmmhStep_law {context : Ctx} {ty latent : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {latentType : FirstOrder latent} {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator)
    (input : Env base context) (point : (ty% ty × latent × ℝ≥0).denote base) :
    (pmmhStep environment (result := result) (latentType := latentType) proposalInterpretation
      estimatorInterpretation).meaning.kernel
        (point, input) =
      pseudoMarginalKernel (proposalSection environment proposalInterpretation input)
        (proposalSectionFinite environment proposalInterpretation input)
        (weightedSection environment (result := result) (latentType := latentType)
          estimatorInterpretation input)
        (weightedSectionFinite environment (result := result) (latentType := latentType)
          estimatorInterpretation input)
        (fun point => point.2.2) (joinedWeight_measurable _ _) point := by
  rw [pmmhStep, mhStep_law]
  refine congrArg (fun kernel : Kernel _ _ => kernel point) (mhKernel_congr ?_ _ _ rfl _ _)
  exact Kernel.ext fun state =>
    pmmhProposal_law proposalInterpretation estimatorInterpretation input state

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Inference
open Ch Ch.Semantics

variable {α : Type} {source : Space α} {context : Ctx} {ty latent : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {latentType : FirstOrder latent}

/-! ### Density estimates and `UnbiasedDensity` -/

/-- A density estimate request is satisfied exactly when `UnbiasedDensity`
holds of the target, the reference and the delivered kernel. -/
@[trust_claim] theorem UnbiasedDensity.iff_sat {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel (Space.product source target) weightSpace)}
    {law : Kernel source target} {estimator : Kernel (Space.product source target) weightSpace} :
    Sat (qualify (densityRequest delivery reference) interface unbiasedDensity) law estimator ↔
      UnbiasedDensity law reference estimator :=
  Iff.rfl

/-- A density estimate answer's satisfaction, read at an interpretation of its
program and one of its exhibit. -/
@[trust_claim] theorem UnbiasedDensity.ofAnswer {encoding : Encoding source environment} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (estimate : ChurchDensityEstimateAnswer source environment result grade program reference
      encoding)
    (programMeaning : Interpretation environment result program)
    (estimatorMeaning :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimate.exhibit) :
    UnbiasedDensity (encoding.read ⟦programMeaning⟧) reference
      ((Encoding.extend result (inner := encoding)).read ⟦estimatorMeaning⟧) := by
  obtain ⟨_, satisfied, delivered, delivers⟩ := law_holds estimate programMeaning
  subst delivers
  have sameEstimator : ⟦delivered⟧ = ⟦estimatorMeaning⟧ :=
    Interpretation.unique delivered estimatorMeaning
  rw [← sameEstimator]
  exact satisfied

/-- An estimator interpretation unbiased for a program's density answers the
density estimate request, with the estimator as its exhibit. -/
@[macro_inline, trust_claim] def UnbiasedDensity.toAnswer {encoding : Encoding source environment}
    {grade : Grade} {program : Code context grade ty} {reference : Kernel source result.space}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (programMeaning : Interpretation environment result program)
    (estimatorMeaning :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (unbiased : UnbiasedDensity (encoding.read ⟦programMeaning⟧) reference
      ((Encoding.extend result (inner := encoding)).read ⟦estimatorMeaning⟧)) :
    ChurchDensityEstimateAnswer source environment result grade program reference encoding where
  exhibit := estimator
  ledger := .nil
  holds := law_holds_of programMeaning ⟨_, unbiased, estimatorMeaning, rfl⟩

/-- A population invariant for an inner kernel at every parameter and point,
read at its mean weight, is unbiased for the scored model's density against the
prior, when that density is the inner kernel's mass. The kernels are joint in
the parameter and the point, as a density estimate delivers them. -/
@[trust_claim] theorem UnbiasedDensity.ofPopulation {β γ : Type} {target : Space β}
    {latentSpace : Space γ} {scored prior : Kernel source target}
    {estimator : Kernel (Space.product source target) weightSpace} {ι : Type} (lanes : Lanes ι)
    (inner : Kernel (Space.product source target) latentSpace)
    (population : Kernel (Space.product source target) (populationSpace ι latentSpace))
    (populationFinite : Kernel.IsSFinite population)
    (invariant : ∀ pair, EmpiricalInvariant lanes (inner pair) (population pair))
    (reads : estimator =
      readEstimate population populationFinite (fun draw => meanWeight lanes draw.2)
        (MeasurableMap.comp (meanWeight_measurable lanes latentSpace)
          (Space.second_measurable (Space.product source target)
            (populationSpace ι latentSpace))))
    (weighted : ∀ parameter, scored parameter =
      (prior parameter).withDensity fun point => inner (parameter, point) Set.univ) :
    UnbiasedDensity scored prior estimator := by
  have unbiased := population_unbiased lanes populationFinite invariant
  rw [← reads] at unbiased
  exact ⟨fun parameter point => inner (parameter, point) Set.univ,
    ⟨unbiased.mean_measurable, weighted⟩, unbiased⟩

/-! ### The pseudo-marginal plan -/

/-- A density estimate answer's exhibit has an interpretation: the one its
delivered kernel is read from. -/
@[trust_claim] theorem ChurchDensityEstimateAnswer.meaning {encoding : Encoding source environment}
    {grade : Grade} {program : Code context grade ty} {reference : Kernel source result.space}
    (estimate : ChurchDensityEstimateAnswer source environment result grade program reference
      encoding) :
    Nonempty (Interpretation (FirstOrderContext.cons result environment) .nnreal
      estimate.exhibit) :=
  let ⟨_, _, _, _, delivered, _⟩ := estimate.holds
  ⟨delivered⟩

/-- The pseudo-marginal chain answers the chain request for a normalized model.
The interpretations and the premises only prove the answer. The exhibit is the
chain's Church code, with the density estimate's exhibit as its estimator, and
the ledger is the estimate's. -/
@[macro_inline, trust_claim] def pseudoMarginalAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure ty} {prior : context ⊢ Prob ty}
    {proposal : (context, ty) ⊢ Prob ty} {initial : context ⊢ Prob (ty × ℝ≥0)}
    (model : Interpretation environment result (.normalize scored))
    (scoredInterpretation : Interpretation environment result scored)
    (mass : MassEvidence (⟦scoredInterpretation⟧.precomp encode measurable))
    (priorInterpretation : Interpretation environment result prior)
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.proposalSection environment proposalInterpretation (encode parameter))
        (Interpretation.proposalSectionFinite environment proposalInterpretation (encode parameter)))
    (estimate : ChurchDensityEstimateAnswer source environment result .sfin scored
      (⟦priorInterpretation⟧.precomp encode measurable) (Encoding.ofPair encode measurable))
    (initialInterpretation : Interpretation environment (.product result .nnreal) initial)
    (approaches : ApproachesTarget ((pseudoMarginalChain (environment := environment)
      (result := result) initial proposal estimate.exhibit).denote initialInterpretation
        (Interpretation.pseudoMarginalStep environment proposalInterpretation
          (chosen estimate.meaning)) encode measurable)
      fun parameter => extendedTarget ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.estimatorSection environment (result := result) (chosen estimate.meaning)
          (encode parameter))
        (Interpretation.estimatorSectionFinite environment (result := result)
          (chosen estimate.meaning) (encode parameter)) Prod.snd) :
    ChurchChainAnswer source environment result encode measurable (.normalize scored) :=
  let core : ChurchChainAnswer source environment result encode measurable (.normalize scored) :=
    Answer.ofView (familyView source environment result encode measurable)
      (lawFamilyDenotation source environment result encode measurable model)
      (Answer.ofGuarantee (S := identitySubject _) rfl
      ⟨rfl, fun parameter => model.probability (encode parameter)⟩
      (pseudoMarginal_converges encode measurable model scoredInterpretation mass
        priorInterpretation proposalInterpretation reversible (chosen estimate.meaning)
        (UnbiasedDensity.ofAnswer estimate scoredInterpretation (chosen estimate.meaning))
        initialInterpretation approaches)
      ⟨pseudoMarginalChain initial proposal estimate.exhibit, initialInterpretation,
        Interpretation.pseudoMarginalStep environment proposalInterpretation
          (chosen estimate.meaning), rfl⟩)
  { exhibit := core.exhibit, ledger := estimate.ledger, holds := core.holds }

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
    (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) (prior : context ⊢ Prob ty)
    (proposal : (context, ty) ⊢ Prob ty) (initial : context ⊢ Prob (ty × ℝ≥0)) :
    Refinement (ChurchChainAnswer source environment result encode measurable
      (.normalize scored)) :=
  Refinement.dependent (Nonempty (Interpretation environment result (.normalize scored)))
    fun model =>
  Refinement.dependent (Nonempty (Interpretation environment result scored))
    fun scoredInterpretation =>
  Refinement.dependent (MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    fun mass =>
  Refinement.dependent (Nonempty (Interpretation environment result prior))
    fun priorInterpretation =>
  Refinement.dependent
      (Nonempty (Interpretation (FirstOrderContext.cons result environment) result proposal))
    fun proposalInterpretation =>
  Refinement.dependent (∀ parameter,
      DetailedBalance ((⟦chosen priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.proposalSection environment (chosen proposalInterpretation)
          (encode parameter))
        (Interpretation.proposalSectionFinite environment (chosen proposalInterpretation)
          (encode parameter)))
    fun reversible =>
  Refinement.dependent (ChurchDensityEstimateAnswer source environment result .sfin scored
      (⟦chosen priorInterpretation⟧.precomp encode measurable) (Encoding.ofPair encode measurable))
    fun estimate =>
  Refinement.dependent (Nonempty (Interpretation environment (.product result .nnreal) initial))
    fun initialInterpretation =>
  Refinement.dependent (ApproachesTarget ((pseudoMarginalChain (environment := environment)
      (result := result) initial proposal estimate.exhibit).denote (chosen initialInterpretation)
        (Interpretation.pseudoMarginalStep environment (chosen proposalInterpretation)
          (chosen estimate.meaning)) encode measurable)
      fun parameter => extendedTarget
        ((⟦chosen priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.estimatorSection environment (result := result)
          (chosen estimate.meaning) (encode parameter))
        (Interpretation.estimatorSectionFinite environment (result := result)
          (chosen estimate.meaning) (encode parameter)) Prod.snd)
    fun approaches =>
  Refinement.solved (pseudoMarginalAnswer source environment result encode measurable
    (chosen model) (chosen scoredInterpretation) mass (chosen priorInterpretation)
    (chosen proposalInterpretation) reversible estimate (chosen initialInterpretation) approaches)

/-! ### The joint form -/

/-- The PMMH chain as Church code. Its state is a parameter and the weighted
draw carried with it, and it returns the parameter and the drawn value. -/
@[trust_claim] def pmmhChain (initial : context ⊢ Prob (ty × latent × ℝ≥0))
    (proposal : (context, ty) ⊢ Prob ty)
    (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)) :
    ChurchChain environment (.product result latentType) where
  state := .product ty (.product latent .nnreal)
  stateType := .product result (.product latentType .nnreal)
  initial := initial
  step := Code.pmmhStep proposal estimator
  ret := ⟨.pair (.fst (.var .head)) (.fst (.snd (.var .head))), ⟨_,
    ValueMeasurable.pair
      (ValueMeasurable.fst (leftType := result) (rightType := .product latentType .nnreal)
        (ValueMeasurable.var _ .head))
      (ValueMeasurable.fst (leftType := latentType) (rightType := .nnreal)
        (ValueMeasurable.snd (leftType := result) (rightType := .product latentType .nnreal)
          (ValueMeasurable.var _ .head)))⟩⟩

/-- The PMMH chain's step at a parameter is Problib's pseudo-marginal kernel for
the sections at the encoded parameter. -/
@[trust_claim] theorem pmmhChain_stepAt (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    {initial : context ⊢ Prob (ty × latent × ℝ≥0)}
    (initialInterpretation :
      Interpretation environment (.product result (.product latentType .nnreal)) initial)
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator)
    (parameter : α) :
    ((pmmhChain (environment := environment) (result := result) (latentType := latentType)
      initial proposal estimator).denote initialInterpretation
        (Interpretation.pmmhStep environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation)
        encode measurable).presented.stepAt parameter =
      pseudoMarginalKernel
        (Interpretation.proposalSection environment proposalInterpretation (encode parameter))
        (Interpretation.proposalSectionFinite environment proposalInterpretation
          (encode parameter))
        (Interpretation.weightedSection environment (result := result) (latentType := latentType)
          estimatorInterpretation (encode parameter))
        (Interpretation.weightedSectionFinite environment (result := result) (latentType :=
          latentType) estimatorInterpretation
          (encode parameter))
        (fun point => point.2.2) (joinedWeight_measurable _ _) :=
  Kernel.ext fun state => Interpretation.pmmhStep_law proposalInterpretation
    estimatorInterpretation (encode parameter) state

/-- At every parameter, the scored model is the prior joined with an inner
kernel, and the estimator's draws are properly weighted for that kernel. -/
@[trust_claim] structure ProperlyWeightedInner {β γ : Type} {thetaSpace : Space β} {latentSpace : Space γ}
    (scored : Kernel source (Space.product thetaSpace latentSpace))
    (prior : Kernel source thetaSpace)
    (estimator : α → Kernel thetaSpace (Space.product latentSpace weightSpace)) : Type where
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
    {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    {initial : context ⊢ Prob (ty × latent × ℝ≥0)}
    (model : Interpretation environment (.product result latentType) (.normalize scored))
    (scoredInterpretation : Interpretation environment (.product result latentType) scored)
    (mass : MassEvidence (⟦scoredInterpretation⟧.precomp encode measurable))
    (priorInterpretation : Interpretation environment result prior)
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.proposalSection environment proposalInterpretation (encode parameter))
        (Interpretation.proposalSectionFinite environment proposalInterpretation (encode
          parameter)))
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator)
    (properlyWeighted : ProperlyWeightedInner (⟦scoredInterpretation⟧.precomp encode measurable)
      (⟦priorInterpretation⟧.precomp encode measurable)
      fun parameter => Interpretation.weightedSection environment (result := result) (latentType :=
        latentType) estimatorInterpretation
        (encode parameter))
    (initialInterpretation :
      Interpretation environment (.product result (.product latentType .nnreal)) initial)
    (approaches : ApproachesTarget ((pmmhChain (environment := environment) (result := result)
      (latentType := latentType) initial proposal estimator).denote initialInterpretation
        (Interpretation.pmmhStep environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation)
        encode measurable)
      fun parameter => extendedTarget ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.weightedSection environment (result := result) (latentType := latentType)
          estimatorInterpretation (encode parameter))
        (Interpretation.weightedSectionFinite environment (result := result) (latentType :=
          latentType) estimatorInterpretation
          (encode parameter)) (fun point => point.2.2)) :
    PresentedInvariantConvergent (⟦model⟧.precomp encode measurable)
      ((pmmhChain (environment := environment) (result := result) (latentType := latentType)
        initial proposal estimator).denote initialInterpretation
          (Interpretation.pmmhStep environment (result := result) (latentType := latentType)
            proposalInterpretation estimatorInterpretation)
          encode measurable).presented := by
  let estimatorAt := fun parameter =>
    Interpretation.weightedSection environment (result := result) (latentType := latentType)
      estimatorInterpretation (encode parameter)
  let estimatorFinite := fun parameter =>
    Interpretation.weightedSectionFinite environment (result := result) (latentType := latentType)
      estimatorInterpretation (encode parameter)
  let target := fun parameter =>
    extendedTarget ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
      (estimatorAt parameter) (estimatorFinite parameter) (fun point => point.2.2)
  have marginal : ∀ parameter,
      (target parameter).map (fun point => (point.1, point.2.1)) (joinedValue_measurable _ _) =
        (⟦scoredInterpretation⟧.precomp encode measurable) parameter := fun parameter =>
    (pseudo_marginal_joint (properlyWeighted.innerFinite parameter) (estimatorFinite parameter)
      (properlyWeighted.properlyWeighted parameter)).trans (properlyWeighted.joined parameter).symm
  have total : ∀ parameter,
      target parameter Set.univ = ENNReal.finite (mass.mass parameter) := fun parameter => by
    have image := Measure.map_apply (target parameter) (fun point => (point.1, point.2.1))
      (joinedValue_measurable _ _) (Space.univ _)
    rw [Set.preimage_univ] at image
    exact image.symm.trans ((congrArg (fun measure => measure Set.univ) (marginal parameter)).trans
      (mass.total parameter))
  have normalizable : ∀ parameter, Measure.IsNormalizable (target parameter) :=
    fun parameter => Measure.IsNormalizable.of_finite_mass (total parameter)
      (mass.positive parameter)
  have invariant : ∀ parameter, KernelInvariant
      (Measure.normalize (target parameter) (normalizable parameter))
      (pseudoMarginalKernel
        (Interpretation.proposalSection environment proposalInterpretation (encode parameter))
        (Interpretation.proposalSectionFinite environment proposalInterpretation (encode parameter))
        (estimatorAt parameter) (estimatorFinite parameter) (fun point => point.2.2)
        (joinedWeight_measurable _ _)) := fun parameter => by
    rw [Measure.normalize_eq_of_total_eq _ _ (total parameter)]
    exact kernel_invariant_smul _ (pseudoMarginalKernel_invariant
      (fun _ => proposalInterpretation.probability _) (reversible parameter)
      (fun _ => estimatorInterpretation.probability _) (joinedWeight_measurable _ _))
  have stationary : ∀ parameter, KernelInvariant
      (Measure.normalize (target parameter) (normalizable parameter))
      (((pmmhChain (environment := environment) (result := result) (latentType := latentType)
        initial proposal estimator).denote initialInterpretation
          (Interpretation.pmmhStep environment (result := result) (latentType := latentType)
            proposalInterpretation estimatorInterpretation)
          encode measurable).presented.stepAt parameter) :=
    fun parameter => (pmmhChain_stepAt (result := result) (latentType := latentType) encode
      measurable
      initialInterpretation
      proposalInterpretation estimatorInterpretation parameter).symm ▸ invariant parameter
  refine projected_chain_converges _ _
    (fun parameter => ⟨Measure.normalize (target parameter) (normalizable parameter),
      Measure.normalize_isProbability _ _⟩) stationary ?_
    fun parameter start => approaches parameter start _ _
      (Measure.normalize_eq_of_total_eq _ (normalizable parameter) (total parameter))
  intro parameter
  rw [normalized_precomp encode measurable model scoredInterpretation mass parameter]
  refine (Measure.normalize_map _ (normalizable parameter) (fun point => (point.1, point.2.1))
    (joinedValue_measurable _ _)).symm.trans ?_
  exact Measure.normalize_congr (marginal parameter) _ _

/-- The PMMH chain answers the chain request for a normalized joint model. The
interpretations and the premises only prove the answer, and the exhibit is the
chain's Church code. -/
@[macro_inline, trust_claim] def pmmhAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (latentType : FirstOrder latent) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure (ty × latent)} {prior : context ⊢ Prob ty}
    {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob (latent × ℝ≥0)}
    {initial : context ⊢ Prob (ty × latent × ℝ≥0)}
    (model : Interpretation environment (.product result latentType) (.normalize scored))
    (scoredInterpretation : Interpretation environment (.product result latentType) scored)
    (mass : MassEvidence (⟦scoredInterpretation⟧.precomp encode measurable))
    (priorInterpretation : Interpretation environment result prior)
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.proposalSection environment proposalInterpretation (encode parameter))
        (Interpretation.proposalSectionFinite environment proposalInterpretation (encode
          parameter)))
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) (.product latentType .nnreal)
        estimator)
    (properlyWeighted : ProperlyWeightedInner (⟦scoredInterpretation⟧.precomp encode measurable)
      (⟦priorInterpretation⟧.precomp encode measurable)
      fun parameter => Interpretation.weightedSection environment (result := result) (latentType :=
        latentType) estimatorInterpretation
        (encode parameter))
    (initialInterpretation :
      Interpretation environment (.product result (.product latentType .nnreal)) initial)
    (approaches : ApproachesTarget ((pmmhChain (environment := environment) (result := result)
      (latentType := latentType) initial proposal estimator).denote initialInterpretation
        (Interpretation.pmmhStep environment (result := result) (latentType := latentType)
          proposalInterpretation estimatorInterpretation)
        encode measurable)
      fun parameter => extendedTarget ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.weightedSection environment (result := result) (latentType := latentType)
          estimatorInterpretation (encode parameter))
        (Interpretation.weightedSectionFinite environment (result := result) (latentType :=
          latentType) estimatorInterpretation
          (encode parameter)) (fun point => point.2.2)) :
    ChurchChainAnswer source environment (.product result latentType) encode measurable
      (.normalize scored) :=
  Answer.ofView (familyView source environment (.product result latentType) encode measurable)
    (lawFamilyDenotation source environment (.product result latentType) encode measurable model)
    (Answer.ofGuarantee (S := identitySubject _) rfl
    ⟨rfl, fun parameter => model.probability (encode parameter)⟩
    (pmmh_converges (result := result) (latentType := latentType) encode measurable model
      scoredInterpretation mass priorInterpretation
      proposalInterpretation reversible estimatorInterpretation properlyWeighted initialInterpretation
      approaches)
    ⟨pmmhChain initial proposal estimator, initialInterpretation,
      Interpretation.pmmhStep environment (result := result) (latentType := latentType)
        proposalInterpretation estimatorInterpretation, rfl⟩)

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
    (proposal : (context, ty) ⊢ Prob ty)
    (estimator : (context, ty) ⊢ Prob (latent × ℝ≥0))
    (initial : context ⊢ Prob (ty × latent × ℝ≥0)) :
    Refinement (ChurchChainAnswer source environment (.product result latentType) encode
      measurable (.normalize scored)) :=
  Refinement.dependent
      (Nonempty (Interpretation environment (.product result latentType) (.normalize scored)))
    fun model =>
  Refinement.dependent (Nonempty (Interpretation environment (.product result latentType) scored))
    fun scoredInterpretation =>
  Refinement.dependent (MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    fun mass =>
  Refinement.dependent (Nonempty (Interpretation environment result prior))
    fun priorInterpretation =>
  Refinement.dependent
      (Nonempty (Interpretation (FirstOrderContext.cons result environment) result proposal))
    fun proposalInterpretation =>
  Refinement.dependent (∀ parameter,
      DetailedBalance ((⟦chosen priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.proposalSection environment (chosen proposalInterpretation)
          (encode parameter))
        (Interpretation.proposalSectionFinite environment (chosen proposalInterpretation)
          (encode parameter)))
    fun reversible =>
  Refinement.dependent
      (Nonempty (Interpretation (FirstOrderContext.cons result environment)
        (.product latentType .nnreal) estimator))
    fun estimatorInterpretation =>
  Refinement.dependent (ProperlyWeightedInner (⟦chosen scoredInterpretation⟧.precomp encode measurable)
      (⟦chosen priorInterpretation⟧.precomp encode measurable)
      fun parameter => Interpretation.weightedSection environment (result := result) (latentType :=
        latentType)
        (chosen estimatorInterpretation) (encode parameter))
    fun properlyWeighted =>
  Refinement.dependent
      (Nonempty (Interpretation environment (.product result (.product latentType .nnreal))
        initial))
    fun initialInterpretation =>
  Refinement.dependent (ApproachesTarget ((pmmhChain (environment := environment)
      (result := result) (latentType := latentType) initial proposal estimator).denote
        (chosen initialInterpretation)
        (Interpretation.pmmhStep environment (result := result) (latentType := latentType) (chosen
          proposalInterpretation)
          (chosen estimatorInterpretation)) encode measurable)
      fun parameter => extendedTarget
        ((⟦chosen priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.weightedSection environment (result := result) (latentType := latentType)
          (chosen estimatorInterpretation)
          (encode parameter))
        (Interpretation.weightedSectionFinite environment (result := result) (latentType :=
          latentType) (chosen estimatorInterpretation)
          (encode parameter)) (fun point => point.2.2))
    fun approaches =>
  Refinement.solved (pmmhAnswer source environment result latentType encode measurable
    (chosen model) (chosen scoredInterpretation) mass (chosen priorInterpretation)
    (chosen proposalInterpretation) reversible (chosen estimatorInterpretation) properlyWeighted
    (chosen initialInterpretation) approaches)

end RePPL.Ag.Continuous
