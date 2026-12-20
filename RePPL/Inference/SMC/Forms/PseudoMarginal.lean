module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.MCMC.Chain
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Inference.Exact.Presentation
public import Probability.Inference.PseudoMarginal
public import Probability.Inference.Reciprocal
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

@[trust_claim] def Syntax.Core.Code.pseudoMarginalProposal {context : Ctx} {ty : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob ℝ≥0) :
    (context, ty × ℝ≥0) ⊢ Prob (ty × ℝ≥0) :=
  ch% state ⊢ do
    let current ← pure state.1
    let proposed ← proposal.rename (Binding.Renaming.lift (Binding.Renaming.weaken (.product ty (.real .nonneg))))
    let estimate ← (estimator.rename (Binding.Renaming.lift (Binding.Renaming.weaken (.product ty (.real .nonneg))))).rename
      (Binding.Renaming.lift (Binding.Renaming.weaken ty))
    pure (proposed, estimate)

@[trust_claim] def Syntax.Core.Code.pseudoMarginalStep {context : Ctx} {ty : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob ℝ≥0) :
    (context, ty × ℝ≥0) ⊢ Prob (ty × ℝ≥0) :=
  Code.mhStep (Code.pseudoMarginalProposal proposal estimator) (ch% state ⊢ toReal state.2)

@[trust_claim] theorem Syntax.Core.Code.pseudoMarginalPair_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) :
    Pure (.pair (.var (.tail .head)) (.var .head) :
      (context, ty, ℝ≥0) ⊢ ty × ℝ≥0) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Type.Ty.total]

@[trust_claim] theorem Syntax.Core.Code.pseudoMarginalPoint_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) : Pure (.fst (.var .head) : (context, ty × ℝ≥0) ⊢ ty) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Type.Ty.total]

@[trust_claim] theorem Syntax.Core.Code.pseudoMarginalWeight_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) :
    Pure (.widen (by decide) (.snd (.var .head)) : (context, ty × ℝ≥0) ⊢ ℝ) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Type.Ty.total]

end RePPL.Ch

namespace RePPL.Inference.SMC.Forms.PseudoMarginal

open Exact MCMC

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference

@[trust_claim] theorem pseudoMarginalPair_measurable {context : Ch.Syntax.Core.Ctx}
    {ty : Ch.Syntax.Type.Ty} (environment : Ch.Carrier.Space.FirstOrderContext context)
    (result : Ch.Syntax.FirstOrder ty) :
    Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons (.real .nonneg)
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      (.product result (.real .nonneg)) (.pair (.var (.tail .head)) (.var .head))
      (Ch.Syntax.Core.Code.pseudoMarginalPair_pure result.total) :=
  Ch.Meaning.Space.ValueMeasurable.pair (Ch.Meaning.Space.ValueMeasurable.var _ (.tail .head))
    (Ch.Meaning.Space.ValueMeasurable.var _ .head)

@[trust_claim] theorem pseudoMarginalWeight_measurable {context : Ch.Syntax.Core.Ctx}
    {ty : Ch.Syntax.Type.Ty} (environment : Ch.Carrier.Space.FirstOrderContext context)
    (result : Ch.Syntax.FirstOrder ty) :
    Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.real .all) (.widen
        (by decide) (.snd (.var .head)))
      (Ch.Syntax.Core.Code.pseudoMarginalWeight_pure result.total) :=
  Ch.Meaning.Space.ValueMeasurable.unary (.widen
      (by decide))
    (Ch.Meaning.Space.ValueMeasurable.snd (leftType := result) (rightType := (.real .nonneg))
      (Ch.Meaning.Space.ValueMeasurable.var
        (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment)
        .head))

section FirstOrderSteps

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Weighting (sectionAt sectionAt_apply sectionAtFinite)

variable {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
  {environment : Ch.Carrier.Space.FirstOrderContext context} {result : Ch.Syntax.FirstOrder ty}

@[trust_claim] theorem pseudoMarginalEstimateFirstOrder
    (environment : Ch.Carrier.Space.FirstOrderContext context)
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment)))
      (.product result (.real .nonneg))
      (.bind
        ((estimator.rename (Ch.Syntax.Binding.Renaming.lift
            (Ch.Syntax.Binding.Renaming.weaken (.product ty (.real .nonneg))))).rename
          (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken ty)))
        (.ret (.pair (.var (.tail .head)) (.var .head)))) :=
  ((estimatorMeaning.rename _
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg))
            environment))).rename
      _ _).bind
    (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.pseudoMarginalPair_pure
      (context := ty :: .product ty (.real .nonneg) :: context) result.total))

@[trust_claim] theorem pseudoMarginalProposalRest
    (environment : Ch.Carrier.Space.FirstOrderContext context) {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment))
      (.product result (.real .nonneg))
      (.bind
        (proposal.rename (Ch.Syntax.Binding.Renaming.lift
          (Ch.Syntax.Binding.Renaming.weaken (.product ty (.real .nonneg)))))
        (.bind
          ((estimator.rename (Ch.Syntax.Binding.Renaming.lift
              (Ch.Syntax.Binding.Renaming.weaken (.product ty (.real .nonneg))))).rename
            (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken ty)))
          (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  (proposalMeaning.rename _ _).bind
    (pseudoMarginalEstimateFirstOrder (result := result) environment estimatorMeaning)

@[trust_claim] theorem pseudoMarginalProposalFirstOrder
    (environment : Ch.Carrier.Space.FirstOrderContext context) {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result (.real .nonneg))
      (Ch.Syntax.Core.Code.pseudoMarginalProposal proposal estimator) :=
  (FirstOrderInterpretation.ret (o := result)
      (Ch.Syntax.Core.Code.pseudoMarginalPoint_pure (context := context) result.total)).bind
    (pseudoMarginalProposalRest environment proposalMeaning estimatorMeaning)

@[trust_claim] theorem pseudoMarginalProposal_delivers {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) estimator)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context)
    (point : (ty% ty × ℝ≥0).denote Ch.Carrier.Base.base) :
    (pseudoMarginalProposalFirstOrder environment proposalMeaning estimatorMeaning).kernel
        (point, input) =
      extendedProposal (sectionAt proposalMeaning.kernel input)
        (sectionAt estimatorMeaning.kernel input)
        (sectionAtFinite (FirstOrderInterpretation.kernel_isSFinite estimatorMeaning) input)
        point := by
  let above := Ch.Carrier.Space.FirstOrderContext.cons result
    (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment)
  rw [extendedProposal_apply]
  let pointReading : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment) result
      _ :=
    FirstOrderInterpretation.ret
      (Ch.Syntax.Core.Code.pseudoMarginalPoint_pure (context := context) result.total)
  have atPoint : pointReading.kernel (point, input) = Measure.dirac result.space point.1 :=
    (FirstOrderInterpretation.kernel_ret_eval
        (Ch.Syntax.Core.Code.pseudoMarginalPoint_pure (context := context) result.total)
        pointReading (point, input)).trans
      (by simp only [phrase_eval, Ch.Syntax.Core.Var.get])
  refine (FirstOrderInterpretation.kernel_bind_point result (pseudoMarginalProposalFirstOrder
      environment proposalMeaning estimatorMeaning) pointReading
      (pseudoMarginalProposalRest environment proposalMeaning estimatorMeaning) (value := point.1)
      atPoint).trans
    ?_
  rw [FirstOrderInterpretation.kernel_bind_apply result _
      (pseudoMarginalEstimateFirstOrder (result := result) environment estimatorMeaning),
    FirstOrderInterpretation.kernel_rename_apply _ proposalMeaning,
    Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken,
    Measure.semiproduct]
  refine congrArg (Measure.bind _) (Kernel.ext fun proposed => ?_)
  have pairMeasurable : MeasurableMap (Ch.Syntax.FirstOrder.real .nonneg).space
      (Ch.Syntax.FirstOrder.product result (.real .nonneg)).space (fun estimate =>
        Ch.Syntax.Core.Phrase.eval Ch.Carrier.Base.base _
          (Ch.Syntax.Core.Code.pseudoMarginalPair_pure
            (context := ty :: .product ty (.real .nonneg) :: context) result.total)
          (estimate, proposed, point.1, point, input)) :=
    MeasurableMap.comp (pseudoMarginalPair_measurable above result)
      (Space.pair_measurable (MeasurableMap.identity (Ch.Syntax.FirstOrder.real .nonneg).space)
        (MeasurableMap.constant (Ch.Syntax.FirstOrder.real .nonneg).space _
          ((proposed, (point.1, (point, input))) : Ch.Syntax.Core.Env Ch.Carrier.Base.base
            (ty :: ty :: .product ty (.real .nonneg) :: context))))
  rw [Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_ret (.real .nonneg)
      (Ch.Syntax.Core.Code.pseudoMarginalPair_pure
        (context := ty :: .product ty (.real .nonneg) :: context) result.total)
      _
      (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.pseudoMarginalPair_pure
        (context := ty :: .product ty (.real .nonneg) :: context) result.total))
      _ pairMeasurable).trans
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply _
      (estimatorMeaning.rename
        (Ch.Syntax.Binding.Renaming.lift
          (Ch.Syntax.Binding.Renaming.weaken (.product ty (.real .nonneg))))
        above),
    FirstOrderInterpretation.kernel_rename_apply _ estimatorMeaning,
    Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken,
    Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken,
    Kernel.attach_apply]
  simp only [phrase_eval, Ch.Syntax.Core.Var.get] <;> rfl

@[trust_claim] theorem pseudoMarginalStepFirstOrder
    (environment : Ch.Carrier.Space.FirstOrderContext context) {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) estimator) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result (.real .nonneg))
      (Ch.Syntax.Core.Code.pseudoMarginalStep proposal estimator) :=
  Chain.mhStepFirstOrder environment
    (pseudoMarginalProposalFirstOrder environment proposalMeaning estimatorMeaning)
    (Ch.Meaning.Safe.of_pure (Ch.Syntax.Core.Code.pseudoMarginalWeight_pure result.total)
      (region := Set.univ))

@[trust_claim] theorem pseudoMarginalStep_delivers {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) estimator)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context)
    (point : (ty% ty × ℝ≥0).denote Ch.Carrier.Base.base) :
    (pseudoMarginalStepFirstOrder environment proposalMeaning estimatorMeaning).kernel
        (point, input) =
      pseudoMarginalKernel (sectionAt proposalMeaning.kernel input)
        (sectionAtFinite (FirstOrderInterpretation.kernel_isSFinite proposalMeaning) input)
        (sectionAt estimatorMeaning.kernel input)
        (sectionAtFinite (FirstOrderInterpretation.kernel_isSFinite estimatorMeaning) input)
        Prod.snd ((Space.second_measurable _ _)) point := by
  refine (Chain.mhStep_delivers (environment := environment)
      (proposal := Ch.Syntax.Core.Code.pseudoMarginalProposal proposal estimator)
      (weight := .widen
        (by decide) (.snd (.var .head)))
      (pseudoMarginalProposalFirstOrder environment proposalMeaning estimatorMeaning)
      (Ch.Meaning.Safe.of_pure (Ch.Syntax.Core.Code.pseudoMarginalWeight_pure result.total)
        (region := Set.univ))
      (pseudoMarginalWeight_measurable environment result) input point).trans
    ?_
  refine congrArg (fun kernel : Kernel _ _ => kernel point)
    (mhKernel_congr ?_ _ _
      (by simp only [phrase_eval, Ch.Syntax.Core.Var.get, Ch.Syntax.Core.UnaryOp.eval] <;> rfl) _ _)
  exact Kernel.ext fun state =>
    (sectionAt_apply _ input state).trans (pseudoMarginalProposal_delivers
      (environment := environment) proposalMeaning estimatorMeaning input state)

end FirstOrderSteps

end RePPL.Inference.SMC.Forms.PseudoMarginal

namespace RePPL.Ch

end RePPL.Ch

namespace RePPL.Inference.SMC.Forms.PseudoMarginal

open Exact MCMC

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

@[trust_claim] def pseudoMarginalChain (initial : context ⊢ Prob (ty × ℝ≥0))
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob ℝ≥0) :
    Presentation.ChurchChain environment result where
  state := .product ty (.real .nonneg)
  stateType := .product result (.real .nonneg)
  initial := initial
  step := Code.pseudoMarginalStep proposal estimator
  ret :=
    ⟨ch% state ⊢ state.1,
      ⟨_,
        ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
          (ValueMeasurable.var _ .head)⟩⟩

@[trust_claim] abbrev ChurchChainAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty) :=
  RePPL.Inference.Core.Law.LawAnswer
    ((Exact.Presentation.churchChainRequest source environment result encode measurable).pullback
      (Exact.Plan.familyView source environment result encode measurable))
    program

@[trust_claim] def ApproachesTarget {β : Type} {target : Space β}
    (chain : Presentation.TypedChain source target) (extended : α → Measure chain.presented.space) :
    Prop :=
  ∀ input start (stationary : Giry.Law chain.presented.space) (factor : ENNReal),
    stationary.val = Measure.smul factor (extended input) → Vanishes fun count =>
      Giry.Law.totalVariation (chain.presented.stateLaw input (chain.presented.point start) count)
        stationary

@[trust_claim] abbrev UnbiasedDensity {β : Type} {target : Space β}
    (scored prior : Kernel source target)
    (estimator : Kernel (Space.product source target) nonnegativeBorel) : Prop :=
  ∃ density : α → β → ENNReal,
    (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
        ∀ input, Measure.IsDensity (scored input) (prior input) (density input)) ∧
      UnbiasedEstimate (fun pair => density pair.1 pair.2) estimator

@[trust_claim] theorem estimatorSection_agrees_kernel (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (estimatorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) estimator)
    (parameter : α) :
    ((estimatorMeaning.kernel).precomp (Exact.Deterministic.densityEncode encode)
          (Exact.Presentation.stepInput_measurable result encode measurable)).precomp
        (fun point => (parameter, point)) (Kernel.pair_left_measurable parameter) =
      (Weighting.sectionAt estimatorMeaning.kernel (encode parameter)) :=
  Kernel.ext fun _ => rfl

private theorem readEstimate_snd {β : Type} {target : Space β}
    (estimator : Kernel target (realSpace .nonneg)) (estimatorFinite : Kernel.IsSFinite estimator) :
    readEstimate estimator estimatorFinite Prod.snd ((Space.second_measurable _ _)) = estimator :=
  Kernel.ext fun point =>
    Measure.map_comp _ (fun value => (point, value)) Prod.snd
      (Kernel.pair_left_measurable (source := target) (target := realSpace .nonneg) point)
      ((Space.second_measurable _ _))

@[trust_claim] theorem pseudoMarginalChain_stepAt_kernel (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob ℝ≥0}
    {initial : context ⊢ Prob (ty × ℝ≥0)}
    (initialMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) initial)
    (stepMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result (.real .nonneg)) (Code.pseudoMarginalStep proposal estimator))
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result proposal)
    (estimatorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) estimator)
    (parameter : α) :
    ((pseudoMarginalChain (environment := environment) (result := result) initial proposal
            estimator).denoteKernel
          initialMeaning stepMeaning encode measurable).presented.stepAt
        parameter =
      pseudoMarginalKernel (Weighting.sectionAt proposalMeaning.kernel (encode parameter))
        (Weighting.sectionAtFinite
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite proposalMeaning)
          (encode parameter))
        (Weighting.sectionAt estimatorMeaning.kernel (encode parameter))
        (Weighting.sectionAtFinite
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite estimatorMeaning)
          (encode parameter))
        Prod.snd ((Space.second_measurable _ _)) :=
  Kernel.ext fun state =>
    pseudoMarginalStep_delivers (environment := environment) proposalMeaning estimatorMeaning
      (encode parameter) state

@[trust_claim] theorem pseudoMarginal_converges_kernel (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {scored : context ⊢ Measure ty}
    {prior : context ⊢ Prob ty} {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0} {initial : context ⊢ Prob (ty × ℝ≥0)}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk scored)))
    (scoredMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result scored)
    (mass : Exact.Weighting.MassEvidence (scoredMeaning.kernel.precomp encode measurable))
    (priorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior)
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((priorMeaning.kernel.precomp encode measurable) parameter)
        (Weighting.sectionAt proposalMeaning.kernel (encode parameter))
        (Weighting.sectionAtFinite
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite proposalMeaning)
          (encode parameter)))
    (estimatorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) estimator)
    (unbiased : UnbiasedDensity (scoredMeaning.kernel.precomp encode measurable)
      (priorMeaning.kernel.precomp encode measurable)
      ((estimatorMeaning.kernel).precomp (Exact.Deterministic.densityEncode encode)
        (Exact.Presentation.stepInput_measurable result encode measurable)))
    (initialMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) initial)
    (stepMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result (.real .nonneg)) (Code.pseudoMarginalStep proposal estimator))
    (approaches : ApproachesTarget
      ((pseudoMarginalChain (environment := environment) (result := result) initial proposal
          estimator).denoteKernel
        initialMeaning stepMeaning encode measurable)
      fun parameter =>
        extendedTarget ((priorMeaning.kernel.precomp encode measurable) parameter)
          (Weighting.sectionAt estimatorMeaning.kernel (encode parameter))
          (Weighting.sectionAtFinite
            (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite estimatorMeaning)
            (encode parameter))
          Prod.snd) :
    PresentedInvariantConvergent (model.kernel.precomp encode measurable)
      ((pseudoMarginalChain (environment := environment) (result := result) initial proposal
          estimator).denoteKernel
        initialMeaning stepMeaning encode measurable).presented := by
  let estimatorAt := fun parameter => Weighting.sectionAt estimatorMeaning.kernel (encode parameter)
  let estimatorFinite := fun parameter =>
    Weighting.sectionAtFinite
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite estimatorMeaning)
      (encode parameter)
  let target := fun parameter =>
    extendedTarget ((priorMeaning.kernel.precomp encode measurable) parameter)
      (estimatorAt parameter) (estimatorFinite parameter) Prod.snd
  have marginal : ∀ parameter,
      (target parameter).map Prod.fst (Space.first_measurable _ _) =
        (scoredMeaning.kernel.precomp encode measurable) parameter := fun parameter => by
    obtain ⟨density, ⟨_, isDensity⟩, jointly⟩ := unbiased
    have read : UnbiasedEstimate (density parameter)
        (readEstimate (estimatorAt parameter) (estimatorFinite parameter) Prod.snd
          ((Space.second_measurable _ _))) := by
      have sectioned := jointly.section parameter
      rw [estimatorSection_agrees_kernel encode measurable estimatorMeaning parameter] at sectioned
      exact (congrArg (UnbiasedEstimate (density parameter))
          (readEstimate_snd (estimatorAt parameter) (estimatorFinite parameter))).mpr
        sectioned
    exact (pseudo_marginal_marginal _ _ read).trans (isDensity parameter).symm
  have total : ∀ parameter,
      target parameter Set.univ = ENNReal.finite (mass.mass parameter) := fun parameter => by
    have image :=
      Measure.map_apply (target parameter) Prod.fst (Space.first_measurable _ _) (Space.univ _)
    rw [Set.preimage_univ, marginal parameter, mass.total parameter] at image
    exact image.symm
  have normalizable : ∀ parameter, Measure.IsNormalizable (target parameter) := fun parameter =>
    Measure.IsNormalizable.of_finite_mass (total parameter) (mass.positive parameter)
  have invariant : ∀ parameter,
      KernelInvariant (Measure.normalize (target parameter) (normalizable parameter))
        (pseudoMarginalKernel (Weighting.sectionAt proposalMeaning.kernel (encode parameter))
          (Weighting.sectionAtFinite
            (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite proposalMeaning)
            (encode parameter))
          (estimatorAt parameter) (estimatorFinite parameter) Prod.snd
          ((Space.second_measurable _ _))) := fun parameter => by
    rw [Measure.normalize_eq_of_total_eq _ _ (total parameter)]
    exact kernel_invariant_smul _
      (pseudoMarginalKernel_invariant
        (fun _ =>
          Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isProbability proposalMeaning _)
        (reversible parameter)
        (fun _ =>
          Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isProbability estimatorMeaning _)
        ((Space.second_measurable _ _)))
  have stationary : ∀ parameter,
      KernelInvariant (Measure.normalize (target parameter) (normalizable parameter))
        (((pseudoMarginalChain (environment := environment) (result := result) initial proposal
              estimator).denoteKernel
            initialMeaning stepMeaning encode measurable).presented.stepAt
          parameter) := fun parameter =>
            (pseudoMarginalChain_stepAt_kernel encode measurable initialMeaning
              stepMeaning proposalMeaning estimatorMeaning parameter).symm ▸ invariant parameter
  refine projected_chain_converges _ _
    (fun parameter =>
      ⟨Measure.normalize (target parameter) (normalizable parameter),
        Measure.normalize_isProbability _ _⟩)
    stationary ?_ fun parameter start =>
      approaches parameter start _ _
        (Measure.normalize_eq_of_total_eq _ (normalizable parameter) (total parameter))
  intro parameter
  rw [Exact.Forms.MonteCarlo.normalized_precomp_kernel encode measurable model scoredMeaning mass parameter]
  refine Eq.trans ?_
    ((Measure.normalize_map _ (normalizable parameter) Prod.fst
        (Space.first_measurable _ _)).symm.trans
      ?_)
  · show Measure.map _ _ _ = _
    exact Measure.map_congr_function _ _ _ (funext fun state => by
      show Phrase.eval base (Val.fst (Val.var .head)) _ _ = _
      simp only [phrase_eval, Var.get])
  exact Measure.normalize_congr (marginal parameter) _ _

@[trust_claim] theorem pseudoMarginal_converges_delivers (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {scored : context ⊢ Measure ty}
    {prior : context ⊢ Prob ty} {proposal : (context, ty) ⊢ Prob ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0} {initial : context ⊢ Prob (ty × ℝ≥0)}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk scored)))
    (scoredMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result scored)
    (mass : Exact.Weighting.MassEvidence (scoredMeaning.kernel.precomp encode measurable))
    (priorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior)
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result proposal)
    (reversible : ∀ parameter,
      DetailedBalance ((priorMeaning.kernel.precomp encode measurable) parameter)
        (Weighting.sectionAt proposalMeaning.kernel (encode parameter))
        (Weighting.sectionAtFinite
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite proposalMeaning)
          (encode parameter)))
    (estimatorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) estimator)
    (unbiased : UnbiasedDensity (scoredMeaning.kernel.precomp encode measurable)
      (priorMeaning.kernel.precomp encode measurable)
      ((estimatorMeaning.kernel).precomp (Exact.Deterministic.densityEncode encode)
        (Exact.Presentation.stepInput_measurable result encode measurable)))
    (initialMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) initial)
    (approaches : ApproachesTarget
      ((pseudoMarginalChain (environment := environment) (result := result) initial proposal
          estimator).denoteKernel
        initialMeaning (pseudoMarginalStepFirstOrder environment proposalMeaning estimatorMeaning)
        encode measurable)
      fun parameter =>
        extendedTarget ((priorMeaning.kernel.precomp encode measurable) parameter)
          (Weighting.sectionAt estimatorMeaning.kernel (encode parameter))
          (Weighting.sectionAtFinite
            (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_isSFinite estimatorMeaning)
            (encode parameter))
          Prod.snd) :
    PresentedInvariantConvergent (model.kernel.precomp encode measurable)
      ((pseudoMarginalChain (environment := environment) (result := result) initial proposal
          estimator).denoteKernel
        initialMeaning (pseudoMarginalStepFirstOrder environment proposalMeaning estimatorMeaning)
        encode measurable).presented :=
  pseudoMarginal_converges_kernel encode measurable model scoredMeaning mass priorMeaning
    proposalMeaning reversible estimatorMeaning unbiased initialMeaning _ approaches

end RePPL.Inference.SMC.Forms.PseudoMarginal
