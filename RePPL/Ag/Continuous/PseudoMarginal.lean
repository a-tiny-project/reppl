import RePPL.Ag.Continuous.MCMC
import RePPL.Ag.Continuous.MonteCarlo
import RePPL.Ag.Continuous.Presentation
import RePPL.Ch.Semantics.Renaming
import Problib.Inference.PseudoMarginal
import Problib.Inference.Reciprocal
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Pseudo-marginal Metropolis–Hastings as Church code.

The chain's state is a point `x` and an estimate `ŵ` of its weight. One step
proposes `x'` from `x`, draws a fresh estimate `ŵ'` at `x'`, and runs the
landed Metropolis step on the pair with weight `ŵ`
(`Code.pseudoMarginalStep`). The current estimate is kept, not redrawn, which
is what makes the chain exact: redrawing it at every step changes the law the
chain leaves invariant (`RePPL.Tests.PseudoMarginal.refresh_breaks_invariance`).

The step's law at a state is Problib's `pseudoMarginalKernel` for the sections
of the proposal and the estimator at the caller's environment
(`pseudoMarginalStep_law`). `pseudoMarginal_converges` proves the chain
converges to a normalized model from a reversible proposal, an estimator
unbiased for the model's density against the prior (`UnbiasedDensity`), and a
chain whose states approach its stationary law from every start. That law is
the normalized extended target, and its point marginal is the normalized model.

`UnbiasedDensity` reads the estimator jointly on parameters and points, as a
density estimate delivers it, and `estimatorSection_agrees` reads that joint
kernel at one parameter as the section the step uses. The plan that answers
the chain request from a density estimate is `pseudoMarginalPlan`, in
`RePPL.Ag.Continuous.ParticleMCMC`. -/

set_option autoImplicit false

namespace RePPL.Ch

/-- Propose a point from the pair's point, draw an estimate at the proposal, and
pair them. -/
@[trust_claim] def Code.pseudoMarginalProposal {context : Ctx} {ty : Ty}
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob ℝ≥0) :
    (context, ty × ℝ≥0) ⊢ Prob (ty × ℝ≥0) :=
  .bind (.ret (.fst (.var .head)))
    (.bind (proposal.rename (Renaming.lift (Renaming.weaken (.product ty .nnreal))))
      (.bind ((estimator.rename (Renaming.lift (Renaming.weaken (.product ty .nnreal)))).rename
          (Renaming.lift (Renaming.weaken ty)))
        (.ret (.pair (.var (.tail .head)) (.var .head)))))

/-- One pseudo-marginal step: the Metropolis step on the pair, weighted by the
estimate it carries. -/
@[trust_claim] def Code.pseudoMarginalStep {context : Ctx} {ty : Ty}
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob ℝ≥0) :
    (context, ty × ℝ≥0) ⊢ Prob (ty × ℝ≥0) :=
  Code.mhStep (Code.pseudoMarginalProposal proposal estimator) (.nnrealToReal (.snd (.var .head)))

/-- The proposal and its estimate, paired beneath their binders. -/
@[trust_claim] theorem Code.pseudoMarginalPair_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (.pair (.var (.tail .head)) (.var .head) :
      (context, ty, ℝ≥0) ⊢ ty × ℝ≥0) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Ty.total]

/-- The estimate carried by the state, read as a real weight. -/
@[trust_claim] theorem Code.pseudoMarginalWeight_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (.nnrealToReal (.snd (.var .head)) : (context, ty × ℝ≥0) ⊢ ℝ) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted, Ty.total]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Inference

namespace Interpretation

@[trust_claim] theorem pseudoMarginalPair_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment))
      (.product result .nnreal) (.pair (.var (.tail .head)) (.var .head))
      (Code.pseudoMarginalPair_pure result.total) :=
  Space.pair_measurable (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)

@[trust_claim] theorem pseudoMarginalWeight_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons (.product result .nnreal) environment) .real
      (.nnrealToReal (.snd (.var .head))) (Code.pseudoMarginalWeight_pure result.total) :=
  ValueMeasurable.nnrealToReal (ValueMeasurable.snd (leftType := result) (rightType := .nnreal)
    (ValueMeasurable.var (FirstOrderContext.cons (.product result .nnreal) environment) .head))

/-- Interpret the pair proposal from the proposal and the estimator. -/
@[trust_claim] noncomputable def pseudoMarginalProposal {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator) :
    Interpretation (FirstOrderContext.cons (.product result .nnreal) environment)
      (.product result .nnreal) (Code.pseudoMarginalProposal proposal estimator) :=
  let above := FirstOrderContext.cons result
    (FirstOrderContext.cons (.product result .nnreal) environment)
  (ret _ (ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.var (FirstOrderContext.cons (.product result .nnreal) environment)
        .head))).bind
    ((proposalInterpretation.rename above _).bind
      (((estimatorInterpretation.rename above _).rename
          (FirstOrderContext.cons result above) _).bind
        (ret (pure := Code.pseudoMarginalPair_pure result.total) _ (pseudoMarginalPair_measurable
          above result))))

/-- Interpret one pseudo-marginal step. -/
@[trust_claim] noncomputable def pseudoMarginalStep {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator) :
    Interpretation (FirstOrderContext.cons (.product result .nnreal) environment)
      (.product result .nnreal) (Code.pseudoMarginalStep proposal estimator) :=
  mhStep environment
    (pseudoMarginalProposal environment proposalInterpretation estimatorInterpretation)
    (pseudoMarginalWeight_measurable environment result)

/-- The estimator as a kernel on points, at a fixed environment. -/
@[trust_claim] noncomputable def estimatorSection {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (input : Env base context) : Kernel result.space weightSpace :=
  estimatorInterpretation.meaning.kernel.precomp _
    (atEnvironment_measurable environment result input)

@[trust_claim] noncomputable def estimatorSectionFinite {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (input : Env base context) :
    Kernel.IsSFinite (estimatorSection environment (result := result) estimatorInterpretation
      input) :=
  estimatorInterpretation.meaning.sfinite.precomp _
    (atEnvironment_measurable environment result input)

/-- The pair proposal's law at a state is Problib's extended proposal of the two
sections. -/
@[trust_claim] theorem pseudoMarginalProposal_law {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (input : Env base context) (point : (ty% ty × ℝ≥0).denote base) :
    (pseudoMarginalProposal environment proposalInterpretation
        estimatorInterpretation).meaning.kernel (point, input) =
      extendedProposal (proposalSection environment proposalInterpretation input)
        (estimatorSection environment (result := result) estimatorInterpretation input)
        (estimatorSectionFinite environment (result := result) estimatorInterpretation input)
        point := by
  rw [extendedProposal_apply, pseudoMarginalProposal, Interpretation.bind_meaning,
    Interpretation.ret_meaning, Meaning.ret_bind_apply, Interpretation.bind_meaning,
    Meaning.bind_apply, rename_apply, Renaming.eval_lift, Renaming.eval_weaken,
    Measure.semiproduct]
  refine congrArg (Measure.bind _) (Kernel.ext fun proposed => ?_)
  rw [Kernel.precomp_apply, bind_ret_apply, rename_apply, rename_apply, Renaming.eval_lift,
    Renaming.eval_weaken, Renaming.eval_lift, Renaming.eval_weaken, Kernel.attach_apply]
  · rfl
  · exact pseudoMarginalPair_measurable (FirstOrderContext.cons result
      (FirstOrderContext.cons (.product result .nnreal) environment)) result
  · exact ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.var _ .head)

/-- One step's law at a state is Problib's pseudo-marginal kernel for the
sections of the proposal and the estimator, with the carried estimate as the
weight. -/
@[trust_claim] theorem pseudoMarginalStep_law {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (input : Env base context) (point : (ty% ty × ℝ≥0).denote base) :
    (pseudoMarginalStep environment proposalInterpretation
        estimatorInterpretation).meaning.kernel (point, input) =
      pseudoMarginalKernel (proposalSection environment proposalInterpretation input)
        (proposalSectionFinite environment proposalInterpretation input)
        (estimatorSection environment (result := result) estimatorInterpretation input)
        (estimatorSectionFinite environment (result := result) estimatorInterpretation input)
        Prod.snd
        (Space.second_measurable _ _) point := by
  rw [pseudoMarginalStep, mhStep_law]
  refine congrArg (fun kernel : Kernel _ _ => kernel point) (mhKernel_congr ?_ _ _ rfl _ _)
  exact Kernel.ext fun state =>
    pseudoMarginalProposal_law proposalInterpretation estimatorInterpretation input state

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Inference
open Ch Ch.Semantics

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The pseudo-marginal chain as Church code. Its state is a point and the
estimate carried with it, and it returns the point. -/
@[trust_claim] def pseudoMarginalChain (initial : context ⊢ Prob (ty × ℝ≥0))
    (proposal : (context, ty) ⊢ Prob ty) (estimator : (context, ty) ⊢ Prob ℝ≥0) :
    ChurchChain environment result where
  state := .product ty .nnreal
  stateType := .product result .nnreal
  initial := initial
  step := Code.pseudoMarginalStep proposal estimator
  ret := ⟨.fst (.var .head), ⟨_, ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
    (ValueMeasurable.var _ .head)⟩⟩

/-- A chain for a Church model, delivered as Church code. -/
@[trust_claim] abbrev ChurchChainAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {grade : Grade}
    (program : Code context grade ty) :=
  Answer (churchLawSubject context grade ty)
    ((churchChainRequest source environment result encode measurable).pullback
      (familyView source environment result encode measurable)) program

/-- From every start state, a chain's state law approaches in total variation
every probability law proportional to `extended` at the same input. -/
@[trust_claim] def ApproachesTarget {β : Type} {target : Space β} (chain : TypedChain source target)
    (extended : α → Measure chain.presented.space) : Prop :=
  ∀ input start (stationary : Giry.Law chain.presented.space) (factor : ENNReal),
    stationary.val = Measure.smul factor (extended input) →
      Vanishes fun count => Giry.Law.totalVariation
        (chain.presented.stateLaw input (chain.presented.point start) count) stationary

/-- A jointly measurable density of the scored kernel against the prior, and an
estimator on parameters and points whose mean at every pair is that density.
It is the satisfaction of a density estimate request, unfolded
(`sat_unbiasedDensity`). -/
@[trust_claim] abbrev UnbiasedDensity {β : Type} {target : Space β} (scored prior : Kernel source target)
    (estimator : Kernel (Space.product source target) weightSpace) : Prop :=
  ∃ density : α → β → ENNReal,
    (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
      ∀ input, Measure.IsDensity (scored input) (prior input) (density input)) ∧
    UnbiasedEstimate (fun pair => density pair.1 pair.2) estimator

/-- The estimator read jointly on parameters and points, at one parameter, is
its section at the encoded parameter: a density estimate delivers the joint
kernel, and the chain's step reads the section. -/
@[trust_claim] theorem estimatorSection_agrees (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {estimator : (context, ty) ⊢ Prob ℝ≥0}
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (parameter : α) :
    (⟦estimatorInterpretation⟧.precomp (densityEncode encode)
        (stepInput_measurable result encode measurable)).precomp (fun point => (parameter, point))
        (Kernel.pair_left_measurable parameter) =
      Interpretation.estimatorSection environment (result := result) estimatorInterpretation
        (encode parameter) :=
  Kernel.ext fun _ => rfl

/-- Reading the estimate off an estimator's draw returns the estimator. -/
private theorem readEstimate_snd {β : Type} {target : Space β}
    (estimator : Kernel target weightSpace) (estimatorFinite : Kernel.IsSFinite estimator) :
    readEstimate estimator estimatorFinite Prod.snd (Space.second_measurable _ _) = estimator :=
  Kernel.ext fun point => (Measure.map_comp _ (fun value => (point, value)) Prod.snd
    (Kernel.pair_left_measurable (source := target) (target := weightSpace) point)
    (Space.second_measurable _ _)).trans (Measure.map_id _)

/-- The chain's step at a parameter is Problib's pseudo-marginal kernel for the
sections at the encoded parameter. -/
@[trust_claim] theorem pseudoMarginalChain_stepAt (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob ℝ≥0}
    {initial : context ⊢ Prob (ty × ℝ≥0)}
    (initialInterpretation : Interpretation environment (.product result .nnreal) initial)
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (parameter : α) :
    ((pseudoMarginalChain (environment := environment) (result := result) initial proposal
      estimator).denote initialInterpretation
        (Interpretation.pseudoMarginalStep environment proposalInterpretation
          estimatorInterpretation) encode measurable).presented.stepAt parameter =
      pseudoMarginalKernel
        (Interpretation.proposalSection environment proposalInterpretation (encode parameter))
        (Interpretation.proposalSectionFinite environment proposalInterpretation
          (encode parameter))
        (Interpretation.estimatorSection environment (result := result) estimatorInterpretation
          (encode parameter))
        (Interpretation.estimatorSectionFinite environment (result := result)
          estimatorInterpretation (encode parameter)) Prod.snd (Space.second_measurable _ _) :=
  Kernel.ext fun state => Interpretation.pseudoMarginalStep_law proposalInterpretation
    estimatorInterpretation (encode parameter) state

/-- The pseudo-marginal chain presents the normalized model. At each parameter
the normalized extended target is invariant for the step, and its point
marginal is the normalized model because the estimate is unbiased for the
model's density. A chain whose states approach it then converges. -/
@[trust_claim] theorem pseudoMarginal_converges (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure ty} {prior : context ⊢ Prob ty}
    {proposal : (context, ty) ⊢ Prob ty} {estimator : (context, ty) ⊢ Prob ℝ≥0}
    {initial : context ⊢ Prob (ty × ℝ≥0)}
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
    (estimatorInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal estimator)
    (unbiased : UnbiasedDensity (⟦scoredInterpretation⟧.precomp encode measurable)
      (⟦priorInterpretation⟧.precomp encode measurable)
      (⟦estimatorInterpretation⟧.precomp (densityEncode encode)
        (stepInput_measurable result encode measurable)))
    (initialInterpretation : Interpretation environment (.product result .nnreal) initial)
    (approaches : ApproachesTarget ((pseudoMarginalChain (environment := environment)
      (result := result) initial proposal estimator).denote initialInterpretation
        (Interpretation.pseudoMarginalStep environment proposalInterpretation
          estimatorInterpretation) encode measurable)
      fun parameter => extendedTarget ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
        (Interpretation.estimatorSection environment (result := result) estimatorInterpretation
          (encode parameter))
        (Interpretation.estimatorSectionFinite environment (result := result)
          estimatorInterpretation (encode parameter)) Prod.snd) :
    PresentedInvariantConvergent (⟦model⟧.precomp encode measurable)
      ((pseudoMarginalChain (environment := environment) (result := result)
        initial proposal estimator).denote initialInterpretation
          (Interpretation.pseudoMarginalStep environment proposalInterpretation
            estimatorInterpretation) encode measurable).presented := by
  let estimatorAt := fun parameter =>
    Interpretation.estimatorSection environment (result := result) estimatorInterpretation (encode parameter)
  let estimatorFinite := fun parameter =>
    Interpretation.estimatorSectionFinite environment (result := result) estimatorInterpretation (encode parameter)
  let target := fun parameter =>
    extendedTarget ((⟦priorInterpretation⟧.precomp encode measurable) parameter)
      (estimatorAt parameter) (estimatorFinite parameter) Prod.snd
  have marginal : ∀ parameter,
      (target parameter).map Prod.fst (Space.first_measurable _ _) =
        (⟦scoredInterpretation⟧.precomp encode measurable) parameter := fun parameter => by
    obtain ⟨density, ⟨_, isDensity⟩, jointly⟩ := unbiased
    have read : UnbiasedEstimate (density parameter)
        (readEstimate (estimatorAt parameter) (estimatorFinite parameter) Prod.snd
          (Space.second_measurable _ _)) := by
      have sectioned := jointly.section parameter
      rw [estimatorSection_agrees encode measurable estimatorInterpretation parameter] at sectioned
      rw [readEstimate_snd]
      exact sectioned
    exact (pseudo_marginal_marginal _ _ read).trans (isDensity parameter).symm
  have total : ∀ parameter,
      target parameter Set.univ = ENNReal.finite (mass.mass parameter) := fun parameter => by
    have image := Measure.map_apply (target parameter) Prod.fst (Space.first_measurable _ _)
      (Space.univ _)
    rw [Set.preimage_univ, marginal parameter, mass.total parameter] at image
    exact image.symm
  have normalizable : ∀ parameter, Measure.IsNormalizable (target parameter) :=
    fun parameter => Measure.IsNormalizable.of_finite_mass (total parameter)
      (mass.positive parameter)
  have invariant : ∀ parameter, KernelInvariant
      (Measure.normalize (target parameter) (normalizable parameter))
      (pseudoMarginalKernel (Interpretation.proposalSection environment proposalInterpretation (encode parameter))
        (Interpretation.proposalSectionFinite environment proposalInterpretation (encode parameter))
        (estimatorAt parameter) (estimatorFinite parameter) Prod.snd
        (Space.second_measurable _ _)) := fun parameter => by
    rw [Measure.normalize_eq_of_total_eq _ _ (total parameter)]
    exact kernel_invariant_smul _ (pseudoMarginalKernel_invariant
      (fun _ => proposalInterpretation.probability _) (reversible parameter)
      (fun _ => estimatorInterpretation.probability _) (Space.second_measurable _ _))
  have stationary : ∀ parameter, KernelInvariant
      (Measure.normalize (target parameter) (normalizable parameter))
      (((pseudoMarginalChain (environment := environment) (result := result)
        initial proposal estimator).denote initialInterpretation
          (Interpretation.pseudoMarginalStep environment proposalInterpretation
            estimatorInterpretation) encode measurable).presented.stepAt parameter) :=
    fun parameter => (pseudoMarginalChain_stepAt encode measurable initialInterpretation
      proposalInterpretation estimatorInterpretation parameter).symm ▸ invariant parameter
  refine projected_chain_converges _ _
    (fun parameter => ⟨Measure.normalize (target parameter) (normalizable parameter),
      Measure.normalize_isProbability _ _⟩) stationary ?_
    fun parameter start => approaches parameter start _ _
      (Measure.normalize_eq_of_total_eq _ (normalizable parameter) (total parameter))
  intro parameter
  rw [normalized_precomp encode measurable model scoredInterpretation mass parameter]
  refine (Measure.normalize_map _ (normalizable parameter) Prod.fst
    (Space.first_measurable _ _)).symm.trans ?_
  exact Measure.normalize_congr (marginal parameter) _ _

end RePPL.Ag.Continuous
