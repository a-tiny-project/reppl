import RePPL.Ag.Templates.SMCP3
import RePPL.Ag.Templates.MH
import RePPL.Ag.Templates.Collapsed
import RePPL.Ag.Continuous.ParticleMCMC
import Problib.Inference.PseudoMarginal.Hastings

/-! # PMMH with an SMC evidence premise

Particle marginal Metropolis–Hastings samples a parameter `θ` from the model
`bind prior inner`, whose law at `θ` is the prior weighted by the mass of the
inner model at `θ`. The chain's state is `θ` and an estimate `ŵ` of that mass.
One step proposes `θ'` from `q(θ, ·)`, runs a sampler for the inner model at
`θ'` to get a fresh `ŵ'`, and takes the Hastings test with the flux
`F((θ, ŵ), (θ', ŵ')) = q(θ, θ') p(θ) ŵ`, where `p` is the prior's density.

The template's premises are answers about code:
- the prior's density against a reference `ν`, and the proposal's density
  against the same `ν`;
- an SMC population answer for the inner model, indexed by the parameters and
  `θ`. Its exhibit is the population program at `θ`; the step reads the
  population's mean weight as `ŵ`.

The template reads the SMC answer only through its contract: the population is
invariant for the inner model at every `(parameter, θ)`, so its mean weight is
unbiased for the inner model's mass (`empirical_mass_unbiased`). It never unfolds
the filter's code. The existing Church MH specialization of the involutive
template certifies the extended target against its own reference semiproduct
the estimator. A bounded pure-density join keeps the original flux step.
Proper weighting separately proves that target's `θ` marginal is the model
(`marginalInvariantRequest`).

"The model at `θ`" is not a separate transformation here. The model is written
`bind prior inner`, and `inner` is already a program under the `θ` binder. An
SMC answer for `inner` under `extendEncode` is the SMC for the model at `θ`.
-/

set_option autoImplicit false

namespace RePPL.Ch

open Semantics

/-- The reverse flux reads the current state as the proposal and the proposal as
the current state, beneath the Uniform binder. -/
def Renaming.fluxReverse {context : Ctx} {ty : Ty} :
    Renaming (ty :: ty :: context) (.unitInterval :: ty :: ty :: context)
  | _, .head => .tail (.tail .head)
  | _, .tail .head => .tail .head
  | _, .tail (.tail boundVar) => .tail (.tail (.tail boundVar))

/-- Move to the proposal when `u · F(x, y) < F(y, x)`, and otherwise stay. The
flux reads the proposal at `.head` and the current state beneath it. -/
def Code.fluxMove {context : Ctx} {ty : Ty} (flux : (context, ty, ty) ⊢ ℝ) :
    (context, ty, ty, 𝕀) ⊢ ty :=
  .ite (.realLt
      (.realMul (.intervalToReal (.var .head)) (flux.rename (Renaming.weaken .unitInterval)))
      (flux.rename Renaming.fluxReverse))
    (.var (.tail .head)) (.var (.tail (.tail .head)))

/-- One Metropolis–Hastings step with a pure flux: propose, draw a Uniform, then
move or stay. -/
def Code.fluxStep {context : Ctx} {ty : Ty} (proposal : (context, ty) ⊢ Prob ty)
    (flux : (context, ty, ty) ⊢ ℝ) : (context, ty) ⊢ Prob ty :=
  .bind proposal (.bind Uniform (.ret (Code.fluxMove flux)))

/-- Inline a returned value without projecting or traversing it. The PMMH
connector substitutes pure density values and keeps every program hole. -/
theorem Code.pmmhPureLet_refines {context : Ctx} {first ty : Ty} {right : Grade}
    (value : context ⊢ first) (body : Code (first :: context) right ty) :
    Phrase.Refines (.bind (.ret value) body)
      (body.subst (Substitution.id.cons value)) := by
  intro environment result interpretation
  obtain ⟨firstType, pure, measurable, bodyReading, reads⟩ := return_bind_reads interpretation
  let substitutionReading := (MeasurableSubstitution.id environment).cons firstType measurable
  refine ⟨bodyReading.subst environment _ substitutionReading, fun input => ?_⟩
  rw [reads]
  change ⟦bodyReading⟧ (Substitution.eval base _ substitutionReading.pure input) = _
  rw [eval_cons _ _ substitutionReading.pure]
  exact congrArg (fun point => ⟦bodyReading⟧ point)
    (Prod.ext rfl (Substitution.eval_id base (MeasurableSubstitution.id environment).pure input))

private theorem pmmh_dropLet {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase context judgment) (value : context ⊢ bound) :
    (phrase.weaken bound).subst (Substitution.id.cons value) = phrase :=
  phrase.subst_single_rename value

/-- Two pure density reads multiply once, in proposal-times-target order. -/
theorem Code.pmmhPureProduct_refines {context : Ctx}
    (target proposal : context ⊢ ℝ≥0) :
    Phrase.Refines
      (.bind (.ret target) (.bind (.ret (proposal.weaken .nnreal))
        (.ret (.nnrealMul (.var .head) (.var (.tail .head))))))
      (.ret (.nnrealMul proposal target)) := by
  refine Phrase.Refines.trans (Code.pmmhPureLet_refines _ _) ?_
  have first :
      (Phrase.bind (.ret (proposal.weaken .nnreal))
        (.ret (.nnrealMul (.var .head) (.var (.tail .head)))) :
          Code (.nnreal :: context) .prob .nnreal).subst (Substitution.id.cons target) =
      (Phrase.bind (.ret proposal) (.ret (.nnrealMul (.var .head) (target.weaken .nnreal))) :
        Code context .prob .nnreal) := by
    simp only [Phrase.subst]
    rw [pmmh_dropLet]
    rfl
  rw [first]
  refine Phrase.Refines.trans (Code.pmmhPureLet_refines _ _) (Phrase.Refines.of_eq ?_)
  simp only [Phrase.subst]
  rw [pmmh_dropLet]
  rfl

/-- The pure forward flux used by the old delivery. -/
def Code.pmmhPureFlux {context : Ctx} {ty : Ty}
    (target : (context, ty) ⊢ ℝ≥0) (proposal : (context, ty, ty) ⊢ ℝ≥0) :
    (context, ty, ty) ⊢ ℝ :=
  .nnrealToReal (.nnrealMul proposal (target.weaken ty))

/-- The reverse proposal reading beneath the forward flux. -/
def Renaming.pmmhReverseProposal {context : Ctx} {ty : Ty} :
    Renaming (ty :: ty :: context) (.nnreal :: ty :: ty :: context) :=
  Renaming.skip .nnreal Renaming.exchange

/-- Pure densities connect the generic Hastings body to the original flux
step. Only the finite density lets are rewritten; the proposal is kept. -/
theorem Code.pmmhHastings_refines {context : Ctx} {ty : Ty}
    (draw : (context, ty) ⊢ Prob ty) (target : (context, ty) ⊢ ℝ≥0)
    (proposal : (context, ty, ty) ⊢ ℝ≥0) :
    Phrase.Refines (Code.hastingsStep draw (.ret target) (.ret proposal))
      (Code.fluxStep draw (Code.pmmhPureFlux target proposal)) := by
  have reverseReads : proposal.rename Renaming.hastingsReverseProposal =
      (proposal.rename Renaming.pmmhReverseProposal).weaken .nnreal := by
    rw [Phrase.weaken, Phrase.rename_comp]
    apply congrArg (fun (contextMap : Renaming (ty :: ty :: context)
      (.nnreal :: .nnreal :: ty :: ty :: context)) => proposal.rename contextMap)
    funext result boundVar
    rcases boundVar with _ | _ | boundVar <;> rfl
  unfold Code.hastingsStep Code.hastingsFlux Code.hastingsReverse
  simp only [Phrase.weaken, Phrase.rename]
  rw [reverseReads]
  refine bind_congr_sound draw (Phrase.Refines.trans
    (bind_source_refines _ (Code.pmmhPureProduct_refines _ _)) ?_)
  refine Phrase.Refines.trans (bind_congr_sound _
    (bind_source_refines _ (Code.pmmhPureProduct_refines _ _))) ?_
  refine Phrase.Refines.trans (Code.pmmhPureLet_refines _ _) ?_
  refine Phrase.Refines.trans (Code.pmmhPureLet_refines _ _) (Phrase.Refines.of_eq ?_)
  simp only [Code.hastingsMove, Code.fluxMove, Code.pmmhPureFlux,
    Phrase.subst, Phrase.rename, Substitution.lift, Substitution.cons, Substitution.id]
  congr 1
  congr 1
  congr 1
  congr 1
  · congr 1
    congr 1
    congr 1
    all_goals
      simp only [Phrase.weaken, ← Phrase.subst_ofRenaming, Phrase.subst_comp]
      simp only [Phrase.nnrealMul, Phrase.subst, Substitution.comp,
        Substitution.ofRenaming, Substitution.lift, Substitution.id,
        Substitution.cons, Phrase.weaken, Phrase.rename]
      congr 1
      all_goals
        simp only [Phrase.weaken, ← Phrase.subst_ofRenaming, Phrase.subst_comp]
        apply Phrase.subst_congr
        intro result boundVar
        rcases boundVar with _ | _ | boundVar <;> rfl
  · congr 1
    congr 1
    all_goals
      simp only [Phrase.weaken, ← Phrase.subst_ofRenaming, Phrase.subst_comp]
      simp only [Phrase.nnrealMul, Phrase.subst, Substitution.comp,
        Substitution.ofRenaming, Substitution.lift, Substitution.id,
        Substitution.cons, Phrase.weaken, Phrase.rename, Renaming.weaken]
      congr 1
      all_goals
        simp only [Phrase.weaken, ← Phrase.subst_ofRenaming, Phrase.subst_comp]
        apply Phrase.subst_congr
        intro result boundVar
        rcases boundVar with _ | _ | boundVar <;> rfl

/-- The pure-density Hastings step and the old flux step join for arbitrary
proposal and density holes. -/
theorem Code.pmmhHastings_joins {context : Ctx} {ty : Ty}
    (draw : (context, ty) ⊢ Prob ty) (target : (context, ty) ⊢ ℝ≥0)
    (proposal : (context, ty, ty) ⊢ ℝ≥0) :
    Phrase.Joins (Code.hastingsStep draw (.ret target) (.ret proposal))
      (Code.fluxStep draw (Code.pmmhPureFlux target proposal)) :=
  ⟨_, Code.pmmhHastings_refines draw target proposal, Phrase.Refines.refl _⟩

theorem Code.fluxMove_pure {context : Ctx} {ty : Ty} {flux : (context, ty, ty) ⊢ ℝ}
    (total : ty.total = true) (fluxPure : Pure flux) : Pure (Code.fluxMove flux) := by
  have forward := (flux.admitted_rename (Renaming.weaken (context := ty :: ty :: context)
    .unitInterval)).trans fluxPure
  have reverse := (flux.admitted_rename Renaming.fluxReverse).trans fluxPure
  change Phrase.admitted _ = true
  simp_all [Code.fluxMove, Phrase.admitted, Ty.total]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction Problib.Inference

theorem fluxMove_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {flux : (context, ty, ty) ⊢ ℝ} {fluxPure : Pure flux}
    (fluxMeasurable : ValueMeasurable
      (FirstOrderContext.cons result (FirstOrderContext.cons result environment)) .real flux
      fluxPure) :
    ValueMeasurable
      (FirstOrderContext.cons .unitInterval
        (FirstOrderContext.cons result (FirstOrderContext.cons result environment)))
      result (Code.fluxMove flux) (Code.fluxMove_pure result.total fluxPure) := by
  let inner := FirstOrderContext.cons .unitInterval
    (FirstOrderContext.cons result (FirstOrderContext.cons result environment))
  intro set
  exact ValueMeasurable.ite
    (ValueMeasurable.realLt
      (ValueMeasurable.realMul
        (ValueMeasurable.intervalToReal (ValueMeasurable.var inner .head))
        (ValueMeasurable.rename fluxMeasurable inner (Renaming.weaken .unitInterval)))
      (ValueMeasurable.rename fluxMeasurable inner Renaming.fluxReverse))
    (ValueMeasurable.var inner (.tail .head))
    (ValueMeasurable.var inner (.tail (.tail .head)))

open Classical in
/-- The move-or-stay value at a Uniform draw, a proposal and a current state. -/
theorem fluxMove_eval {context : Ctx} {ty : Ty}
    {flux : (context, ty, ty) ⊢ ℝ} (fluxPure : Pure flux)
    (pure : Pure (Code.fluxMove flux)) (draw : (ty% 𝕀).denote base)
    (proposed current : ty.denote base) (input : Env base context) :
    (Code.fluxMove flux).eval base pure (draw, (proposed, (current, input))) =
      if Dedekind.lt (Dedekind.mul draw.val (flux.eval base fluxPure (proposed, current, input)))
          (flux.eval base fluxPure (current, proposed, input))
      then proposed else current := by
  have forwardRenamed := congrFun (Phrase.eval_rename base flux
    (Renaming.weaken (context := ty :: ty :: context) .unitInterval)
    ((flux.admitted_rename (Renaming.weaken .unitInterval)).trans fluxPure))
    (draw, (proposed, (current, input)))
  have reverseRenamed := congrFun (Phrase.eval_rename base flux Renaming.fluxReverse
    ((flux.admitted_rename Renaming.fluxReverse).trans fluxPure))
    (draw, (proposed, (current, input)))
  simp only [JDen.comap] at forwardRenamed reverseRenamed
  have atReverse : Renaming.eval base (Renaming.fluxReverse (context := context) (ty := ty))
      ((draw, (proposed, (current, input))) : Env base (.unitInterval :: ty :: ty :: context)) =
        ((current, proposed, input) : Env base (ty :: ty :: context)) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    rcases boundVar with _ | _ | boundVar <;> simp [Renaming.fluxReverse, Var.get] <;> rfl
  rw [Renaming.eval_weaken] at forwardRenamed
  rw [atReverse] at reverseRenamed
  unfold Code.fluxMove
  simp only [Phrase.eval]
  rw [forwardRenamed, reverseRenamed]
  split
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) _ = true at test
    simp only [boolIndicator, decide_eq_true_eq] at test
    exact (ite_eq_left test).symm
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) _ = false at test
    simp only [boolIndicator, decide_eq_false_iff_not] at test
    exact (ite_eq_right test).symm

namespace Interpretation

/-- Interpret one flux step from its proposal and the measurability of its
flux. -/
noncomputable def fluxStep {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    {flux : (context, ty, ty) ⊢ ℝ} {fluxPure : Pure flux}
    (fluxMeasurable : ValueMeasurable
      (FirstOrderContext.cons result (FirstOrderContext.cons result environment)) .real flux
      fluxPure) :
    Interpretation (FirstOrderContext.cons result environment) result
      (Code.fluxStep proposal flux) :=
  proposalInterpretation.bind ((uniform _).bind
    (ret _ (fluxMove_measurable (environment := environment) fluxMeasurable)))

/-- The flux read at a fixed environment, as a function of the pair
`(current, proposed)`. -/
noncomputable def fluxSection {context : Ctx} {ty : Ty} (flux : (context, ty, ty) ⊢ ℝ)
    (fluxPure : Pure flux) (input : Env base context) :
    ty.denote base × ty.denote base → Problib.Measure.Real.Carrier :=
  fun pair => flux.eval base fluxPure (pair.2, pair.1, input)

theorem fluxSection_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {flux : (context, ty, ty) ⊢ ℝ} {fluxPure : Pure flux}
    (fluxMeasurable : ValueMeasurable
      (FirstOrderContext.cons result (FirstOrderContext.cons result environment)) .real flux
      fluxPure)
    (input : Env base context) :
    MeasurableMap (Space.product result.space result.space) borel
      (fluxSection flux fluxPure input) :=
  MeasurableMap.comp fluxMeasurable
    (Space.pair_measurable (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.constant _ environment.space input)))

/-- One flux step's law at a state is Problib's Metropolis–Hastings kernel for
the proposal's section and the involutive acceptance of the flux under the
swap, both read at the caller's environment. This is the kernel
`hastings_invariant` and `pseudo_marginal_hastings_invariant` speak of. -/
theorem fluxStep_law {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    {flux : (context, ty, ty) ⊢ ℝ} {fluxPure : Pure flux}
    (fluxMeasurable : ValueMeasurable
      (FirstOrderContext.cons result (FirstOrderContext.cons result environment)) .real flux
      fluxPure)
    (input : Env base context) (state : ty.denote base) :
    (fluxStep environment proposalInterpretation fluxMeasurable).meaning.kernel
        (state, input) =
      mhKernel (proposalSection environment proposalInterpretation input)
        (proposalSectionFinite environment proposalInterpretation input)
        (involutiveAccept swap (fluxSection flux fluxPure input))
        (involutiveAccept_measurable swap (Space.swap_measurable _ _)
          (fluxSection_measurable (environment := environment) fluxMeasurable input))
        state := by
  classical
  apply Measure.ext
  intro set setMeasurable
  change (proposalInterpretation.meaning.bind
    ((uniform _).bind (ret _ (fluxMove_measurable (environment := environment)
      fluxMeasurable))).meaning).kernel
    ((state, input) : Env base (ty :: context)) set = _
  rw [Meaning.bind_apply, Measure.bind_apply _ _ setMeasurable,
    apply_eq_lintegral_indicator _ setMeasurable,
    lintegral_mhKernel _ _ _ _ _
      (ENNRealMeasurable.indicator setMeasurable (ENNRealMeasurable.constant _ _))]
  apply lintegral_congr
  intro proposed
  change ((uniform _).bind (ret _ (fluxMove_measurable (environment := environment)
    fluxMeasurable))).meaning.kernel
    ((proposed, (state, input)) : Env base (ty :: ty :: context)) set = _
  rw [bind_ret_apply]
  refine (Measure.map_apply _ _ _ setMeasurable).trans ?_
  change uniform01 _ = _
  let reading := fluxSection flux fluxPure input
  let event : Set UnitInterval := fun draw =>
    Dedekind.lt (Dedekind.mul draw.val (reading (state, proposed))) (reading (proposed, state))
  have eventMeasurable : unitBorel.Measurable event :=
    measurable_lt (measurable_mul unitInclusion_measurable (MeasurableMap.constant _ _ _))
      (MeasurableMap.constant _ _ _)
  have accept : involutiveAccept swap reading (state, proposed) = uniform01 event := rfl
  have atMostOne := involutiveAccept_le_one swap reading (state, proposed)
  have region : Set.preimage (fun draw => (Code.fluxMove flux).eval base
        (Code.fluxMove_pure result.total fluxPure) (draw, (proposed, (state, input)))) set =
      fun draw => set (if event draw then proposed else state) := by
    apply Set.ext
    intro draw
    exact Iff.of_eq (congrArg set (fluxMove_eval fluxPure
      (Code.fluxMove_pure result.total fluxPure) draw proposed state input))
  refine (congrArg uniform01.toOuterMeasure.measure region).trans ?_
  change uniform01 _ = _
  rw [accept]
  by_cases here : set proposed <;> by_cases there : set state
  · have whole : (fun draw => set (if event draw then proposed else state)) = Set.univ := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there, Set.univ]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_true, ENNReal.mul_one]
    rw [whole, uniform01_univ, ENNReal.add_comm, ENNReal.sub_add_cancel]
    rw [← accept]
    exact atMostOne
  · have exact : (fun draw => set (if event draw then proposed else state)) = event := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_true, ite_false,
      ENNReal.mul_one, ENNReal.mul_zero, ENNReal.add_zero]
    rw [exact]
  · have rest : (fun draw => set (if event draw then proposed else state)) =
        Set.complement event := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there, Set.complement]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_true, ite_false,
      ENNReal.mul_one, ENNReal.mul_zero, ENNReal.zero_add]
    rw [rest, uniform01_isProbability.apply_complement eventMeasurable]
  · have nothing : (fun draw => set (if event draw then proposed else state)) = Set.empty := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there, Set.empty]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_false,
      ENNReal.mul_zero, ENNReal.add_zero]
    rw [nothing]
    exact Measure.empty_apply uniform01

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ag.Continuous
open Ch Ch.Semantics

/-! ### The model and the step as Church code -/

section Code

variable {context : Ctx} {theta latent : Ty}

/-- The model over `θ`: draw `θ` from the prior, run the inner model at `θ`, and
return `θ`. Its law is the prior weighted by the inner model's mass at `θ`. It is
the collapse of `inner` under `prior`, spelled once. -/
abbrev pmmhModel (prior : context ⊢ Measure theta) (inner : (context, theta) ⊢ Measure latent) :
    context ⊢ Measure theta :=
  Code.collapse prior inner

/-- The estimator at `θ`: run the population program at `θ` and return its mean
weight. -/
def pmmhEstimator (count : Nat)
    (population : (context, theta) ⊢ Prob (populationTy count latent)) :
    (context, theta) ⊢ Prob ℝ≥0 :=
  .bind population (.ret (meanWeightValue count))

/-- Draw the extended state from the prior and the estimator at its parameter.
The estimator is the population program's mean; it remains an opaque hole. -/
def pmmhExtendedDraw (prior : context ⊢ Measure theta)
    (estimator : (context, theta) ⊢ Prob ℝ≥0) : context ⊢ Measure (theta × ℝ≥0) :=
  .bind prior (.bind estimator (.ret (.pair (.var (.tail .head)) (.var .head))))

/-- Weight the extended draw by its estimate. The parameter marginal is the
model only after the separate unbiased-estimator certificate is applied. -/
def pmmhExtendedModel (prior : context ⊢ Measure theta)
    (estimator : (context, theta) ⊢ Prob ℝ≥0) : context ⊢ Measure (theta × ℝ≥0) :=
  .bind (pmmhExtendedDraw prior estimator)
    (.bind (.score (.snd (.var .head))) (.ret (.var (.tail .head))))

/-- Read a value over `θ` at the state's parameter. -/
def stateSubstitution :
    RePPL.Ch.Substitution (theta :: context) ((.product theta .nnreal) :: context)
  | _, .head => .fst (.var .head)
  | _, .tail boundVar => .var (.tail boundVar)

/-- Read the proposal density `q(θ' | θ)` at the proposed state's parameter,
over the current state's. -/
def transitionSubstitution :
    RePPL.Ch.Substitution (theta :: theta :: context)
      ((.product theta .nnreal) :: (.product theta .nnreal) :: context)
  | _, .head => .fst (.var .head)
  | _, .tail .head => .fst (.var (.tail .head))
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

end Code

section Values

variable {context : Ctx} (environment : FirstOrderContext context) {theta : Ty}
  (thetaType : FirstOrder theta)

theorem stateSubstitution_measurable :
    MeasurableSubstitution (FirstOrderContext.cons thetaType environment)
      (FirstOrderContext.cons (.product thetaType .nnreal) environment)
      stateSubstitution where
  pure := fun boundVar => by
    cases boundVar with
    | head =>
        have total := thetaType.total
        change Phrase.admitted _ = true
        simp_all [stateSubstitution, Phrase.admitted, Ty.total]
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact ValueMeasurable.fst (rightType := .nnreal) (ValueMeasurable.var _ .head)
    | tail boundVar => exact ValueMeasurable.var _ (.tail boundVar)

theorem transitionSubstitution_measurable :
    MeasurableSubstitution (FirstOrderContext.cons thetaType
        (FirstOrderContext.cons thetaType environment))
      (FirstOrderContext.cons (.product thetaType .nnreal)
        (FirstOrderContext.cons (.product thetaType .nnreal) environment))
      transitionSubstitution where
  pure := fun boundVar => by
    rcases boundVar with _ | _ | boundVar
    · have total := thetaType.total
      change Phrase.admitted _ = true
      simp_all [transitionSubstitution, Phrase.admitted, Ty.total]
    · have total := thetaType.total
      change Phrase.admitted _ = true
      simp_all [transitionSubstitution, Phrase.admitted, Ty.total]
    · exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    rcases boundVar with _ | _ | boundVar
    · exact ValueMeasurable.fst (rightType := .nnreal) (ValueMeasurable.var _ .head)
    · exact ValueMeasurable.fst (rightType := .nnreal) (ValueMeasurable.var _ (.tail .head))
    · exact ValueMeasurable.var _ (.tail (.tail boundVar))

/-- The state's estimate `ŵ`. -/
def carriedValue :
    ChurchValue (FirstOrderContext.cons (.product thetaType .nnreal) environment) .nnreal :=
  ⟨.snd (.var .head), ⟨_, ValueMeasurable.snd (leftType := thetaType)
    (ValueMeasurable.var _ .head)⟩⟩

/-- The extended target's density at a state, `p(θ) ŵ`: the prior density at
the state's parameter times its estimate. -/
def pmmhEstimate
    (priorDensity : ChurchValue (FirstOrderContext.cons thetaType environment) .nnreal) :
    ChurchValue (FirstOrderContext.cons (.product thetaType .nnreal) environment) .nnreal :=
  (substValue priorDensity stateSubstitution
    (stateSubstitution_measurable environment thetaType)).mul (carriedValue environment thetaType)

/-- The proposal density on extended states ignores their carried estimates.
The fresh estimate is drawn from the reference's own conditional estimator. -/
def pmmhProposalDensity
    (proposalDensity : ChurchValue (FirstOrderContext.cons thetaType
      (FirstOrderContext.cons thetaType environment)) .nnreal) :
    ChurchValue (FirstOrderContext.cons (.product thetaType .nnreal)
      (FirstOrderContext.cons (.product thetaType .nnreal) environment)) .nnreal :=
  substValue proposalDensity transitionSubstitution
    (transitionSubstitution_measurable environment thetaType)

theorem pmmhProposalDensity_eval
    (proposalDensity : ChurchValue (FirstOrderContext.cons thetaType
      (FirstOrderContext.cons thetaType environment)) .nnreal)
    (proposed current : theta.denote base × NNReal) (input : Env base context) :
    (pmmhProposalDensity environment thetaType proposalDensity).eval (proposed, current, input) =
      proposalDensity.eval (proposed.1, current.1, input) := by
  rw [pmmhProposalDensity, substValue_eval]
  apply congrArg proposalDensity.eval
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  rcases boundVar with _ | _ | boundVar <;> rfl

/-- The forward flux `q(θ' | θ) p(θ) ŵ` from the current state at `.tail .head`
to the proposed state at `.head`, through the reals. -/
def pmmhFlux (priorDensity : ChurchValue (FirstOrderContext.cons thetaType environment) .nnreal)
    (proposalDensity : ChurchValue (FirstOrderContext.cons thetaType
      (FirstOrderContext.cons thetaType environment)) .nnreal) :
    ChurchValue (FirstOrderContext.cons (.product thetaType .nnreal)
      (FirstOrderContext.cons (.product thetaType .nnreal) environment)) .real :=
  let flux := (substValue proposalDensity transitionSubstitution
    (transitionSubstitution_measurable environment thetaType)).mul
      ((pmmhEstimate environment thetaType priorDensity).weaken (.product thetaType .nnreal))
  ⟨.nnrealToReal flux.value, ⟨flux.evidence.pure,
    ValueMeasurable.nnrealToReal flux.evidence.measurable⟩⟩

theorem pmmhEstimate_eval
    (priorDensity : ChurchValue (FirstOrderContext.cons thetaType environment) .nnreal)
    (state : theta.denote base × NNReal) (input : Env base context) :
    (pmmhEstimate environment thetaType priorDensity).eval (state, input) =
      NNReal.mul (priorDensity.eval (state.1, input)) state.2 := by
  rw [pmmhEstimate, ChurchValue.mul_eval, substValue_eval]
  refine congrArg (fun value => NNReal.mul value state.2) (congrArg priorDensity.eval ?_)
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

end Values

/-- The PMMH step: propose `θ'` and a fresh estimate at `θ'` from the
population program, then take the Hastings test with the flux
`q(θ' | θ) p(θ) ŵ`. -/
def pmmhHastingsStep {context : Ctx} {environment : FirstOrderContext context} {theta latent : Ty}
    (thetaType : FirstOrder theta) (count : Nat) (proposal : (context, theta) ⊢ Prob theta)
    (population : (context, theta) ⊢ Prob (populationTy count latent))
    (priorDensity : ChurchValue (FirstOrderContext.cons thetaType environment) .nnreal)
    (proposalDensity : ChurchValue (FirstOrderContext.cons thetaType
      (FirstOrderContext.cons thetaType environment)) .nnreal) :
    (context, theta × ℝ≥0) ⊢ Prob (theta × ℝ≥0) :=
  Code.fluxStep (Code.pseudoMarginalProposal proposal (pmmhEstimator count population))
    (pmmhFlux environment thetaType priorDensity proposalDensity).value

/-! ### The request -/

section Request

variable {α : Type} (source : Space α) {theta : Ty} (thetaType : FirstOrder theta)

/-- A chain over `θ` and an auxiliary estimate: at every parameter, the kernel
leaves some extended target invariant whose `θ` marginal is the target. -/
@[implicit_reducible] def marginalInvariantRequest
    (delivery : Interface (α → Kernel (FirstOrder.product thetaType .nnreal).space
      (FirstOrder.product thetaType .nnreal).space)) :
    Request (Kernel source thetaType.space) :=
  request delivery fun target kernel => ∀ parameter,
    ∃ extended : Measure (FirstOrder.product thetaType .nnreal).space,
      KernelInvariant extended (kernel parameter) ∧
        extended.map Prod.fst (Space.first_measurable _ _) = target parameter

variable {context : Ctx} (environment : FirstOrderContext context)
  (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
  {encoding : Encoding source environment}

/-- A PMMH chain for a model over `θ`, delivered as Church code over the state
`(θ, ŵ)`. -/
abbrev ChurchMarginalInvariantAnswer (model : context ⊢ Measure theta) :=
  Answer (churchLawSubject context .sfin theta)
    ((marginalInvariantRequest source thetaType
      (churchKernelFamily environment (.product thetaType .nnreal) encode)).pullback
      (familyView source environment thetaType encode measurable))
    model

/-- The class form of `ChurchMarginalInvariantAnswer`. -/
abbrev Encoded.ChurchMarginalInvariantAnswer (model : context ⊢ Measure theta)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.ChurchMarginalInvariantAnswer source thetaType environment encoding.encode
    encoding.measurable
    model

end Request

/-! ### The template -/

section Template

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {theta latent : Ty} {thetaType : FirstOrder theta} {latentType : FirstOrder latent}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {count : Nat} [NeZero count]
  {encoding : Encoding source environment}

/-- The law of a program, read as a reference, is s-finite. -/
noncomputable def programReferenceFinite {grade : Grade} {program : Code context grade theta}
    (meaning : Nonempty (Interpretation environment thetaType program)) :
    Kernel.IsSFinite (⟦chosen meaning⟧.precomp encode measurable) :=
  (chosen meaning).meaning.sfinite.precomp encode measurable

/-- The inner model's mass at `θ` is measurable in `θ`. -/
theorem innerMass_measurable {inner : (context, theta) ⊢ Measure latent}
    (innerMeaning : Interpretation (FirstOrderContext.cons thetaType environment) latentType inner)
    (input : Env base context) :
    ENNRealMeasurable thetaType.space
      (fun value => ⟦innerMeaning⟧ (value, input) Set.univ) := by
  have mass : (fun value => ⟦innerMeaning⟧ (value, input) Set.univ) = fun value =>
      lintegral (sectionAt ⟦innerMeaning⟧ input value) (fun _ => ENNReal.one) :=
    funext fun value => by rw [lintegral_const, ENNReal.one_mul]; rfl
  rw [mass]
  exact Kernel.lintegral_measurable _ (ENNRealMeasurable.constant _ _)

/-- The model's law is the prior weighted by the inner model's mass. -/
theorem pmmhModel_apply {prior : context ⊢ Measure theta}
    {inner : (context, theta) ⊢ Measure latent}
    (priorMeaning : Interpretation environment thetaType prior)
    (innerMeaning : Interpretation (FirstOrderContext.cons thetaType environment) latentType inner)
    (input : Env base context)
    {reference : Measure thetaType.space} {priorDensity : theta.denote base → ENNReal}
    (priorMeasurable : ENNRealMeasurable thetaType.space priorDensity)
    (priorIsDensity : ⟦priorMeaning⟧ input = reference.withDensity priorDensity) :
    ⟦priorMeaning.bind (innerMeaning.bind (Interpretation.ret (.var (.tail .head))
        (ValueMeasurable.var (FirstOrderContext.cons latentType
          (FirstOrderContext.cons thetaType environment)) (.tail .head))))⟧ input =
      reference.withDensity (fun value =>
        ENNReal.mul (priorDensity value) (⟦innerMeaning⟧ (value, input) Set.univ)) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [Interpretation.kernel, Interpretation.bind_meaning, Meaning.bind_apply,
    Measure.lintegral_bind _ _ functionMeasurable]
  change lintegral (⟦priorMeaning⟧ input) _ = _
  rw [priorIsDensity, lintegral_withDensity _ priorMeasurable
      (Kernel.lintegral_measurable _ functionMeasurable),
    lintegral_withDensity _ (ENNRealMeasurable.mul priorMeasurable
      (innerMass_measurable (environment := environment) (thetaType := thetaType) innerMeaning
        input)) functionMeasurable]
  apply lintegral_congr
  intro value
  rw [Kernel.precomp_apply]
  change ENNReal.mul (priorDensity value) (lintegral ((innerMeaning.bind (Interpretation.ret
    (.var (.tail .head)) (ValueMeasurable.var (FirstOrderContext.cons latentType
      (FirstOrderContext.cons thetaType environment)) (.tail .head)))).meaning.kernel
        (value, input)) function) = _
  rw [Interpretation.bind_ret_apply, lintegral_map _ _ _ functionMeasurable]
  change ENNReal.mul _ (lintegral _ (fun _ => function value)) = _
  rw [lintegral_const, ENNReal.mul_assoc, ENNReal.mul_comm (function value)]

/-- The reference for the extended state keeps the parameter that selected the
estimator: first draw `theta` from its reference, then its estimate. -/
noncomputable def pmmhExtendedReference
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (estimator : Kernel (Space.product source thetaType.space) weightSpace)
    (estimatorFinite : Kernel.IsSFinite estimator) :
    Kernel source (Space.product thetaType.space weightSpace) :=
  (reference.attach referenceFinite).comp
    ((estimator.attach estimatorFinite).map (fun point => (point.1.2, point.2))
      (Space.pair_measurable
        (MeasurableMap.comp (Space.second_measurable source thetaType.space)
          (Space.first_measurable _ _))
        (Space.second_measurable _ _)))

/-- The extended reference remains s-finite as a parameterized kernel. -/
noncomputable def pmmhExtendedReferenceFinite
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (estimator : Kernel (Space.product source thetaType.space) weightSpace)
    (estimatorFinite : Kernel.IsSFinite estimator) :
    Kernel.IsSFinite (pmmhExtendedReference referenceFinite estimator estimatorFinite) :=
  referenceFinite.attach.comp
    (estimatorFinite.attach.map (fun point => (point.1.2, point.2))
      (Space.pair_measurable
        (MeasurableMap.comp (Space.second_measurable source thetaType.space)
          (Space.first_measurable _ _))
        (Space.second_measurable _ _)))

/-- At a caller, the reference is exactly the semiproduct used by the existing
pseudo-marginal extended target. No parameter-independent estimator is chosen. -/
theorem pmmhExtendedReference_apply
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (estimator : Kernel (Space.product source thetaType.space) weightSpace)
    (estimatorFinite : Kernel.IsSFinite estimator) (parameter : α) :
    pmmhExtendedReference referenceFinite estimator estimatorFinite parameter =
      (reference parameter).semiproduct
        (estimator.precomp (fun value => (parameter, value))
          (Kernel.pair_left_measurable parameter))
        (estimatorFinite.precomp _ (Kernel.pair_left_measurable parameter)) := by
  rw [pmmhExtendedReference, Kernel.comp_apply, Kernel.attach_apply, Measure.bind_map]
  change (reference parameter).bind _ = (reference parameter).bind _
  apply congrArg (fun kernel => (reference parameter).bind kernel)
  apply Kernel.ext
  intro value
  simp only [Kernel.precomp_apply, Kernel.attach_apply]
  change ((estimator.attach estimatorFinite) (parameter, value)).map
    (fun point => (point.1.2, point.2)) _ = _
  rw [Kernel.attach_apply, Measure.map_comp]

/-- The estimator's interpretation, from the population program's. -/
noncomputable def pmmhEstimatorMeaning (environment : FirstOrderContext context)
    (thetaType : FirstOrder theta) (latentType : FirstOrder latent)
    {population : (context, theta) ⊢ Prob (populationTy count latent)}
    (populationMeaning : Interpretation (FirstOrderContext.cons thetaType environment)
      (populationType count latentType) population) :
    Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      (pmmhEstimator count population) :=
  populationMeaning.bind (Interpretation.ret (meanWeightValue count)
    (meanWeightEvidence count (FirstOrderContext.cons thetaType environment) latentType).measurable)

/-- Interpret the extended draw without reading inside the estimator. -/
noncomputable def pmmhExtendedDrawMeaning {prior : context ⊢ Measure theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (priorMeaning : Interpretation environment thetaType prior)
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) : Interpretation environment (.product thetaType .nnreal)
      (pmmhExtendedDraw prior estimator) :=
  priorMeaning.bind (estimatorMeaning.bind
    (Interpretation.ret _ (Interpretation.pseudoMarginalPair_measurable environment thetaType)))

/-- The extended draw is the prior semiproduct its own estimator section. -/
theorem pmmhExtendedDraw_apply {prior : context ⊢ Measure theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (priorMeaning : Interpretation environment thetaType prior)
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) (input : Env base context) :
    ⟦pmmhExtendedDrawMeaning priorMeaning estimatorMeaning⟧ input =
      (⟦priorMeaning⟧ input).semiproduct
        (Interpretation.estimatorSection environment (result := thetaType) estimatorMeaning input)
        (Interpretation.estimatorSectionFinite environment (result := thetaType)
          estimatorMeaning input) := by
  rw [Interpretation.kernel, pmmhExtendedDrawMeaning, Interpretation.bind_meaning,
    Meaning.bind_apply, Measure.semiproduct]
  apply congrArg (Measure.bind _)
  apply Kernel.ext
  intro value
  rw [Kernel.precomp_apply, Interpretation.bind_ret_apply, Kernel.attach_apply]
  rfl

/-- Interpret the same extended target that the old marginal proof projects. -/
noncomputable def pmmhExtendedModelMeaning {prior : context ⊢ Measure theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (priorMeaning : Interpretation environment thetaType prior)
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) : Interpretation environment (.product thetaType .nnreal)
      (pmmhExtendedModel prior estimator) :=
  (pmmhExtendedDrawMeaning priorMeaning estimatorMeaning).bind
    ((Interpretation.score _ (ValueMeasurable.snd (leftType := thetaType)
        (ValueMeasurable.var _ .head))).bind
      (Interpretation.ret (.var (.tail .head)) (ValueMeasurable.var _ (.tail .head))))

/-- The weighted draw has density `p(theta) * weight` against the caller's
reference semiproduct estimator. This fact does not require proper weighting. -/
theorem pmmhExtendedModel_apply {prior : context ⊢ Measure theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (priorMeaning : Interpretation environment thetaType prior)
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) (input : Env base context)
    {reference : Measure thetaType.space} {density : theta.denote base → ENNReal}
    (densityMeasurable : ENNRealMeasurable thetaType.space density)
    (priorLaw : ⟦priorMeaning⟧ input = reference.withDensity density) :
    ⟦pmmhExtendedModelMeaning priorMeaning estimatorMeaning⟧ input =
      (reference.semiproduct
        (Interpretation.estimatorSection environment (result := thetaType) estimatorMeaning input)
        (Interpretation.estimatorSectionFinite environment (result := thetaType)
          estimatorMeaning input)).withDensity
        (fun point => ENNReal.mul (density point.1) (ENNReal.finite point.2)) := by
  rw [Interpretation.kernel, pmmhExtendedModelMeaning]
  rw [Interpretation.bind_score_ret_apply _ _
    (ValueMeasurable.snd (leftType := thetaType) (ValueMeasurable.var _ .head))]
  change (⟦pmmhExtendedDrawMeaning priorMeaning estimatorMeaning⟧ input).withDensity _ = _
  rw [pmmhExtendedDraw_apply, priorLaw,
    Measure.semiproduct_withDensity_left _ densityMeasurable]
  simp only [Phrase.eval, Var.get]
  exact Measure.withDensity_withDensity _
    (densityMeasurable.comp (Space.first_measurable thetaType.space weightSpace))
    (finite_weight_measurable (Space.second_measurable thetaType.space weightSpace))

/-- The parameterized reference reads exactly the Church estimator family. -/
noncomputable def pmmhReference {reference : Kernel source thetaType.space}
    (referenceFinite : Kernel.IsSFinite reference)
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) : Kernel source (FirstOrder.product thetaType .nnreal).space :=
  pmmhExtendedReference referenceFinite
    (⟦estimatorMeaning⟧.precomp (extendEncode encode)
      (extendEncode_measurable thetaType measurable))
    (estimatorMeaning.meaning.sfinite.precomp _
      (extendEncode_measurable thetaType measurable))

noncomputable def pmmhReferenceFinite {reference : Kernel source thetaType.space}
    (referenceFinite : Kernel.IsSFinite reference)
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) : Kernel.IsSFinite
      (pmmhReference (encode := encode) (measurable := measurable) referenceFinite
        estimatorMeaning) :=
  pmmhExtendedReferenceFinite referenceFinite _
    (estimatorMeaning.meaning.sfinite.precomp _
      (extendEncode_measurable thetaType measurable))

/-- A caller sees the same reference as the original extended target. -/
theorem pmmhReference_apply {reference : Kernel source thetaType.space}
    (referenceFinite : Kernel.IsSFinite reference)
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) (parameter : α) :
    pmmhReference (encode := encode) (measurable := measurable) referenceFinite estimatorMeaning
        parameter =
      (reference parameter).semiproduct
        (Interpretation.estimatorSection environment (result := thetaType) estimatorMeaning
          (encode parameter))
        (Interpretation.estimatorSectionFinite environment (result := thetaType)
          estimatorMeaning (encode parameter)) := by
  rw [pmmhReference, pmmhExtendedReference_apply]
  rfl

/-- Lift the prior's density to the same extended target, using the estimator
only as an interpreted probability program. Proper weighting is not a premise.
-/
@[macro_inline] def pmmhTargetDensity {prior : context ⊢ Measure theta}
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (priorDensity : Encoded.ChurchDensityAnswer source environment thetaType .sfin
      prior reference encoding)
    (priorMeaning : Nonempty (Interpretation environment thetaType prior))
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) :
    Encoded.ChurchDensityAnswer source environment (.product thetaType .nnreal) .sfin
      (pmmhExtendedModel prior estimator)
      (pmmhReference (encode := encoding.encode) (measurable := encoding.measurable) referenceFinite
        estimatorMeaning) encoding where
  exhibit := pmmhEstimate environment thetaType priorDensity.exhibit
  ledger := priorDensity.ledger
  holds := by
    obtain ⟨priorMeaning⟩ := priorMeaning
    obtain ⟨witness, ⟨priorMeasurable, priorIsDensity⟩, priorRealizes⟩ :=
      law_holds priorDensity priorMeaning
    let density := pmmhEstimate environment thetaType priorDensity.exhibit
    let extendedMeaning := pmmhExtendedModelMeaning priorMeaning estimatorMeaning
    refine law_holds_of extendedMeaning
      ⟨fun parameter state => ENNReal.finite (density.eval (state, encoding.encode parameter)),
        ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · exact finite_weight_measurable (MeasurableMap.comp density.evidence.measurable
        (extendEncode_measurable (.product thetaType .nnreal) encoding.measurable))
    · intro parameter
      rw [Kernel.precomp_apply, pmmhReference_apply]
      have atParameter : ENNRealMeasurable thetaType.space (witness parameter) :=
        Kernel.jointly_measurable_slice priorMeasurable parameter
      rw [pmmhExtendedModel_apply priorMeaning estimatorMeaning (encoding.encode parameter)
        atParameter (priorIsDensity parameter)]
      apply congrArg
      funext state
      change ENNReal.mul (witness parameter state.1) (ENNReal.finite state.2) =
        ENNReal.finite ((pmmhEstimate environment thetaType priorDensity.exhibit).eval
          (state, encoding.encode parameter))
      rw [pmmhEstimate_eval, ← ENNReal.finite_mul_finite, priorRealizes]

/-- Lift the asymmetric proposal density to the reference semiproduct its
fresh estimator. The estimator's law cancels because it belongs to that
reference, not because it is unfolded or normalized. -/
@[macro_inline] def pmmhExtendedProposalDensity {proposal : (context, theta) ⊢ Prob theta}
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (proposalDensity : Encoded.ChurchDensityAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) thetaType .prob proposal
      (constantReference thetaType reference) (Encoding.extend thetaType (inner := encoding)))
    (proposalMeaning : Nonempty (Interpretation (FirstOrderContext.cons thetaType environment)
      thetaType proposal))
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) :
    Encoded.ChurchDensityAnswer (Space.product source (FirstOrder.product thetaType .nnreal).space)
      (FirstOrderContext.cons (.product thetaType .nnreal) environment)
      (.product thetaType .nnreal) .prob
      (Code.pseudoMarginalProposal proposal estimator)
      (constantReference (.product thetaType .nnreal)
        (pmmhReference (encode := encoding.encode) (measurable := encoding.measurable)
          referenceFinite
          estimatorMeaning)) (Encoding.extend (.product thetaType .nnreal) (inner := encoding))
            where
  exhibit := pmmhProposalDensity environment thetaType proposalDensity.exhibit
  ledger := proposalDensity.ledger
  holds := by
    obtain ⟨proposalMeaning⟩ := proposalMeaning
    obtain ⟨witness, ⟨proposalMeasurable, proposalIsDensity⟩, proposalRealizes⟩ :=
      law_holds proposalDensity proposalMeaning
    let density := pmmhProposalDensity environment thetaType proposalDensity.exhibit
    let extendedMeaning := Interpretation.pseudoMarginalProposal environment proposalMeaning
      estimatorMeaning
    refine law_holds_of extendedMeaning
      ⟨fun parameter state => ENNReal.finite
        (density.eval (state, parameter.2, encoding.encode parameter.1)),
        ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · exact finite_weight_measurable (MeasurableMap.comp density.evidence.measurable
        (extendEncode_measurable (.product thetaType .nnreal)
          (extendEncode_measurable (.product thetaType .nnreal) encoding.measurable)))
    · intro parameter
      rw [Kernel.precomp_apply]
      change (Interpretation.pseudoMarginalProposal environment proposalMeaning
          estimatorMeaning).meaning.kernel (parameter.2, encoding.encode parameter.1) =
        (pmmhReference (encode := encoding.encode) (measurable := encoding.measurable)
          referenceFinite
          estimatorMeaning parameter.1).withDensity (fun state => ENNReal.finite
            ((pmmhProposalDensity environment thetaType proposalDensity.exhibit).eval
              (state, parameter.2, encoding.encode parameter.1)))
      rw [Interpretation.pseudoMarginalProposal_law, pmmhReference_apply]
      let q := fun pair : theta.denote base × theta.denote base =>
        witness (parameter.1, pair.1) pair.2
      have qMeasurable : ENNRealMeasurable (Space.product thetaType.space thetaType.space) q :=
        proposalMeasurable.comp (Space.pair_measurable
          (Space.pair_measurable (MeasurableMap.constant _ _ parameter.1)
            (Space.first_measurable _ _)) (Space.second_measurable _ _))
      have represents : ∀ current,
          Interpretation.proposalSection environment proposalMeaning (encoding.encode parameter.1)
              current =
            (reference parameter.1).withDensity (fun proposed => q (current, proposed)) :=
        fun current => proposalIsDensity (parameter.1, current)
      rw [extendedProposal_represents qMeasurable represents]
      apply congrArg
      funext state
      rw [pmmhProposalDensity_eval]
      change witness (parameter.1, parameter.2.1) state.1 =
        ENNReal.finite (proposalDensity.exhibit.eval
          (state.1, extendEncode encoding.encode (parameter.1, parameter.2.1)))
      exact (proposalRealizes (parameter.1, parameter.2.1) state.1).symm

/-- The existing MH specialization certifies the extended target. A bounded
pure-density join delivers the old flux step, with the estimator hole kept.
Its proof ledger is the two density ledgers; proper weighting belongs only to
the separate marginal certificate. -/
@[macro_inline] def pmmhExtendedInvariant {prior : context ⊢ Measure theta}
    {proposal : (context, theta) ⊢ Prob theta}
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (priorDensity : Encoded.ChurchDensityAnswer source environment thetaType .sfin
      prior reference encoding)
    (proposalDensity : Encoded.ChurchDensityAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) thetaType .prob proposal
      (constantReference thetaType reference) (Encoding.extend thetaType (inner := encoding)))
    (priorMeaning : Nonempty (Interpretation environment thetaType prior))
    (proposalMeaning : Nonempty (Interpretation (FirstOrderContext.cons thetaType environment)
      thetaType proposal))
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (estimatorMeaning : Interpretation (FirstOrderContext.cons thetaType environment) .nnreal
      estimator) :
    Encoded.ChurchInvariantAnswer source environment (.product thetaType .nnreal)
      (pmmhExtendedModel prior estimator) encoding :=
  joinedInvariant
    (mh (proposal := Code.pseudoMarginalProposal proposal estimator)
      (targetDensity := densityCodeOfValue
        (pmmhTargetDensity referenceFinite priorDensity priorMeaning estimatorMeaning))
      (proposalDensity := densityCodeOfValue
        (pmmhExtendedProposalDensity referenceFinite proposalDensity proposalMeaning
          estimatorMeaning))
      (modelMeaning := ⟨pmmhExtendedModelMeaning (chosen priorMeaning) estimatorMeaning⟩)
      (proposalMeaning := ⟨Interpretation.pseudoMarginalProposal environment
        (chosen proposalMeaning) estimatorMeaning⟩)
      (referenceFinite := ⟨fun parameter =>
        (pmmhReferenceFinite (encode := encoding.encode) (measurable := encoding.measurable)
          referenceFinite
          estimatorMeaning).measure parameter⟩))
    (Code.fluxStep (Code.pseudoMarginalProposal proposal estimator)
      (pmmhFlux environment thetaType priorDensity.exhibit proposalDensity.exhibit).value)
    (by
      obtain ⟨proposalMeaning⟩ := proposalMeaning
      exact ⟨Interpretation.fluxStep environment
        (Interpretation.pseudoMarginalProposal environment proposalMeaning estimatorMeaning)
        (pmmhFlux environment thetaType priorDensity.exhibit
          proposalDensity.exhibit).evidence.measurable⟩)
    (Code.pmmhHastings_joins (Code.pseudoMarginalProposal proposal estimator)
      (pmmhEstimate environment thetaType priorDensity.exhibit).value
      (pmmhProposalDensity environment thetaType proposalDensity.exhibit).value)

/-- The estimator's mean at `θ` is the inner model's mass there, when the
population is invariant for the inner model at `θ`. This is the only fact the
template reads off the SMC answer's contract. -/
theorem pmmhEstimator_mean {population : (context, theta) ⊢ Prob (populationTy count latent)}
    {inner : (context, theta) ⊢ Measure latent}
    (populationMeaning : Interpretation (FirstOrderContext.cons thetaType environment)
      (populationType count latentType) population)
    (innerMeaning : Interpretation (FirstOrderContext.cons thetaType environment) latentType inner)
    (input : Env base context) (value : theta.denote base)
    (invariant : EmpiricalInvariant (churchLanes count) (⟦innerMeaning⟧ (value, input))
      (⟦populationMeaning⟧ (value, input))) :
    lintegral (⟦pmmhEstimatorMeaning environment thetaType latentType populationMeaning⟧
        (value, input)) (fun weight => ENNReal.finite weight) =
      ⟦innerMeaning⟧ (value, input) Set.univ := by
  rw [Interpretation.kernel, pmmhEstimatorMeaning, Interpretation.bind_ret_apply populationMeaning
    _ (meanWeightEvidence count (FirstOrderContext.cons thetaType environment)
      latentType).measurable]
  refine (lintegral_map _ _ _ (finite_weight_measurable
    (MeasurableMap.identity weightSpace))).trans ?_
  rw [← empirical_mass_unbiased invariant]
  apply lintegral_congr
  intro draws
  exact congrArg ENNReal.finite (meanWeight_eval count _ draws _)

/-- `pseudoMarginal`: Metropolis–Hastings over `θ` for any scored model, with the
Hastings test on the pair `(θ, ŵ)`, where `ŵ` is a density estimate of the
model against the prior's law, drawn at each proposal and kept with the state.
The premises are the prior's density and the proposal's density against one
s-finite reference, the prior's interpretation, which fixes the estimate's
reference, and the density estimate. The flux is `q(θ' | θ) p(θ) ŵ`.

At every parameter the step leaves the extended target `ν(dθ) m(θ, dŵ) p(θ) ŵ`
invariant: the involutive core at the MH swap (`pmmhExtendedInvariant`), which
reads the estimator only as an interpreted probability program. Its `θ`
marginal is the scored model, because the estimate's mean at `θ` is the
model's density against the prior's law (`pseudo_marginal_marginal`). -/
@[macro_inline] def pseudoMarginal {scored : context ⊢ Measure theta}
    {prior : context ⊢ Measure theta} {proposal : (context, theta) ⊢ Prob theta}
    {reference : Kernel source thetaType.space} [referenceFinite : SFiniteKernel reference]
    (priorDensity : Encoded.ChurchDensityAnswer source environment thetaType .sfin
      prior reference encoding)
    (proposalDensity : Encoded.ChurchDensityAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) thetaType .prob proposal
      (constantReference thetaType reference) (Encoding.extend thetaType (inner := encoding)))
    (scoredInterpreted : Nonempty (Interpretation environment thetaType scored))
    (priorMeaning : Nonempty (Interpretation environment thetaType prior))
    (proposalMeaning : Nonempty (Interpretation (FirstOrderContext.cons thetaType environment)
      thetaType proposal))
    (estimate : ChurchDensityEstimateAnswer source environment thetaType .sfin scored
      (encoding.read ⟦chosen priorMeaning⟧) encoding) :
    Encoded.ChurchMarginalInvariantAnswer source thetaType environment scored encoding where
  exhibit := Code.fluxStep (Code.pseudoMarginalProposal proposal estimate.exhibit)
    (pmmhFlux environment thetaType priorDensity.exhibit proposalDensity.exhibit).value
  ledger := (priorDensity.ledger.append proposalDensity.ledger).append estimate.ledger
  holds := by
    let priorReading := chosen priorMeaning
    obtain ⟨priorWitness, ⟨priorMeasurable, priorIsDensity⟩, priorRealizes⟩ :=
      law_holds priorDensity priorReading
    obtain ⟨proposalMeaning⟩ := proposalMeaning
    obtain ⟨proposalWitness, ⟨_, proposalIsDensity⟩, proposalRealizes⟩ :=
      law_holds proposalDensity proposalMeaning
    let scoredMeaning := chosen scoredInterpreted
    let estimatorMeaning := chosen estimate.meaning
    obtain ⟨massDensity, ⟨massMeasurable, massIsDensity⟩, massUnbiased⟩ :=
      UnbiasedDensity.ofAnswer estimate scoredMeaning estimatorMeaning
    let fluxValue := pmmhFlux environment thetaType priorDensity.exhibit proposalDensity.exhibit
    let stepMeaning := Interpretation.fluxStep environment
      (Interpretation.pseudoMarginalProposal environment proposalMeaning estimatorMeaning)
      fluxValue.evidence.measurable
    refine law_holds_of scoredMeaning
      ⟨fun parameter => sectionAt ⟦stepMeaning⟧ (encoding.encode parameter),
        fun parameter => ?_, ⟨stepMeaning, fun _ => rfl⟩⟩
    let input := encoding.encode parameter
    let estimate : theta.denote base × NNReal → NNReal := fun state =>
      (pmmhEstimate environment thetaType priorDensity.exhibit).eval (state, input)
    have estimateMeasurable :
        MeasurableMap (Space.product thetaType.space weightSpace) weightSpace estimate :=
      MeasurableMap.comp
        (pmmhEstimate environment thetaType priorDensity.exhibit).evidence.measurable
        (Interpretation.atEnvironment_measurable environment (.product thetaType .nnreal) input)
    have priorAt : ENNRealMeasurable thetaType.space (priorWitness parameter) :=
      priorMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ parameter)
        (MeasurableMap.identity _))
    have massAt : ENNRealMeasurable thetaType.space (massDensity parameter) :=
      massMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ parameter)
        (MeasurableMap.identity _))
    have meanAt : ∀ value, lintegral (Interpretation.estimatorSection environment
        (result := thetaType) estimatorMeaning input value) (fun weight => ENNReal.finite weight) =
          massDensity parameter value :=
      (massUnbiased.section parameter).mean_eq
    have unbiased : UnbiasedEstimate (fun value => ENNReal.mul (priorWitness parameter value)
          (massDensity parameter value))
        (readEstimate (Interpretation.estimatorSection environment (result := thetaType)
            estimatorMeaning input)
          (Interpretation.estimatorSectionFinite environment (result := thetaType)
            estimatorMeaning input) estimate estimateMeasurable) := by
      refine ⟨fun value => ?_, fun value => ?_⟩
      · rw [readEstimate_apply]
        exact (estimatorMeaning.probability (value, input)).map _ _
      · rw [readEstimate_apply]
        refine (lintegral_map _ _ _ (finite_weight_measurable
          (MeasurableMap.identity weightSpace))).trans ?_
        rw [← priorRealizes parameter value, ← meanAt value]
        refine Eq.trans ?_ (lintegral_smul _ _ (finite_weight_measurable
          (MeasurableMap.identity weightSpace)))
        apply lintegral_congr
        intro weight
        rw [ENNReal.finite_mul_finite]
        exact congrArg ENNReal.finite
          (pmmhEstimate_eval environment thetaType priorDensity.exhibit (value, weight) input)
    refine ⟨extendedTarget (reference parameter)
        (Interpretation.estimatorSection environment (result := thetaType) estimatorMeaning input)
        (Interpretation.estimatorSectionFinite environment (result := thetaType)
          estimatorMeaning input) estimate, ?_, ?_⟩
    · let core := pmmhExtendedInvariant referenceFinite.sfinite priorDensity proposalDensity
        ⟨priorReading⟩ ⟨proposalMeaning⟩ estimatorMeaning
      obtain ⟨coreReading, coreSections⟩ := core.realization
      have kernelAgreement : core.witness parameter = sectionAt ⟦stepMeaning⟧ input := by
        rw [← coreSections parameter]
        exact congrArg (fun kernel => sectionAt kernel input) (coreReading.unique stepMeaning)
      have targetAgreement :
          ⟦pmmhExtendedModelMeaning priorReading estimatorMeaning⟧ input =
            extendedTarget (reference parameter)
              (Interpretation.estimatorSection environment (result := thetaType)
                estimatorMeaning input)
              (Interpretation.estimatorSectionFinite environment (result := thetaType)
                estimatorMeaning input) estimate := by
        rw [pmmhExtendedModel_apply priorReading estimatorMeaning input priorAt
          (priorIsDensity parameter)]
        unfold extendedTarget
        apply congrArg
        funext state
        change ENNReal.mul (priorWitness parameter state.1) (ENNReal.finite state.2) =
          ENNReal.finite ((pmmhEstimate environment thetaType priorDensity.exhibit).eval
            (state, input))
        rw [pmmhEstimate_eval, ← ENNReal.finite_mul_finite, priorRealizes]
      have certified := ((Request.pullback_sat _ _ _ _).mp core.satisfaction).2 parameter
      rw [law_target_apply core (pmmhExtendedModelMeaning priorReading estimatorMeaning),
        targetAgreement, kernelAgreement] at certified
      exact certified
    · have samePrior : ⟦chosen priorMeaning⟧ = ⟦priorReading⟧ :=
        Interpretation.unique (chosen priorMeaning) priorReading
      have scoredAt : ⟦scoredMeaning⟧ input =
          ((⟦priorReading⟧.precomp encoding.encode encoding.measurable) parameter).withDensity
            (massDensity parameter) := by
        have isDensity := massIsDensity parameter
        rw [samePrior] at isDensity
        exact isDensity
      have priorAtLaw : (⟦priorReading⟧.precomp encoding.encode encoding.measurable) parameter =
          (reference parameter).withDensity (priorWitness parameter) :=
        priorIsDensity parameter
      refine (pseudo_marginal_marginal _ estimateMeasurable unbiased).trans ?_
      change _ = ⟦scoredMeaning⟧ input
      rw [scoredAt, priorAtLaw, Measure.withDensity_withDensity _ priorAt massAt]

/-- The population's mean weight, read jointly at the parameters and `θ`, is
Problib's mean-weight reading of the population. -/
theorem pmmhEstimator_reads {population : (context, theta) ⊢ Prob (populationTy count latent)}
    (populationMeaning : Interpretation (FirstOrderContext.cons thetaType environment)
      (populationType count latentType) population) :
    (Encoding.extend thetaType (inner := encoding)).read
        ⟦pmmhEstimatorMeaning environment thetaType latentType populationMeaning⟧ =
      readEstimate ((Encoding.extend thetaType (inner := encoding)).read ⟦populationMeaning⟧)
        (populationMeaning.meaning.sfinite.precomp _
          (Encoding.extend thetaType (inner := encoding)).measurable)
        (fun draw => meanWeight (churchLanes count) draw.2)
        (MeasurableMap.comp (meanWeight_measurable (churchLanes count) latentType.space)
          (Space.second_measurable (Space.product source thetaType.space)
            (populationSpace (Shape.Index [count]) latentType.space))) := by
  refine Kernel.ext fun pair => ?_
  rw [readEstimate_apply]
  refine (Interpretation.bind_ret_apply populationMeaning _
    (meanWeightEvidence count (FirstOrderContext.cons thetaType environment)
      latentType).measurable (densityEncode encoding.encode pair)).trans ?_
  exact Measure.map_congr_function _ _ _ (funext fun draws =>
    meanWeight_eval count (meanWeightEvidence count (FirstOrderContext.cons thetaType environment)
      latentType).pure draws (densityEncode encoding.encode pair))

/-- `populationMass`: the collapsed model's density against the prior's law is
the inner model's mass at `θ`, and the mean weight of an SMC population for the
inner model at `θ` estimates it. The answer reads the SMC answer only through
its population contract (`UnbiasedDensity.ofPopulation`), and its ledger is the
SMC answer's. -/
@[macro_inline] def populationMass {prior : context ⊢ Measure theta}
    {inner : (context, theta) ⊢ Measure latent}
    (priorMeaning : Nonempty (Interpretation environment thetaType prior))
    (evidence : Encoded.ChurchWeightedPopulationAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) latentType count inner
        (Encoding.extend thetaType (inner := encoding))) :
    ChurchDensityEstimateAnswer source environment thetaType .sfin
      (.bind prior (.bind inner (.ret (.var (.tail .head)))))
      (encoding.read ⟦chosen priorMeaning⟧) encoding where
  exhibit := pmmhEstimator count evidence.exhibit
  ledger := evidence.ledger
  holds := by
    obtain ⟨innerMeaning, _, invariant, ⟨populationMeaning, populationLaw⟩⟩ := law_view evidence
    subst populationLaw
    let modelMeaning : HigherOrder.FirstOrderInterpretation environment thetaType
        (Code.collapse prior inner) :=
      (HigherOrder.FirstOrderInterpretation.ofInterpretation (chosen priorMeaning)).bind
        (innerMeaning.bind ⟨by exact trivial⟩)
    let estimatorMeaning := pmmhEstimatorMeaning environment thetaType latentType populationMeaning
    have unbiased : UnbiasedDensity (encoding.read modelMeaning.kernel)
        (encoding.read ⟦chosen priorMeaning⟧)
        ((Encoding.extend thetaType (inner := encoding)).read ⟦estimatorMeaning⟧) :=
      UnbiasedDensity.ofPopulation (churchLanes count)
        ((Encoding.extend thetaType (inner := encoding)).read innerMeaning.kernel)
        ((Encoding.extend thetaType (inner := encoding)).read ⟦populationMeaning⟧)
        (populationMeaning.meaning.sfinite.precomp _
          (Encoding.extend thetaType (inner := encoding)).measurable)
        invariant (pmmhEstimator_reads populationMeaning)
        fun parameter =>
          (kernel_collapse_apply thetaType latentType modelMeaning (encoding.encode parameter)).trans
            (congrArg (fun kernel => (Kernel.toFun kernel (encoding.encode parameter)).withDensity
                fun point => innerMeaning.kernel (point, encoding.encode parameter) Set.univ)
              (HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation (chosen priorMeaning)))
    exact law_view_of modelMeaning
      ⟨_, unbiased, estimatorMeaning, rfl⟩

/-- `pmmh`: Metropolis–Hastings over `θ` for the model `bind prior inner`, with
the Hastings test on the pair `(θ, ŵ)`, where `ŵ` is the mean weight of an SMC
population for the inner model at `θ`. It is `pseudoMarginal` at the density
estimate `populationMass`, so the model is the collapse of `inner` under
`prior`, and the SMC answer is read only through its population contract. -/
@[macro_inline] def pmmh {prior : context ⊢ Measure theta}
    {inner : (context, theta) ⊢ Measure latent} {proposal : (context, theta) ⊢ Prob theta}
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (priorDensity : Encoded.ChurchDensityAnswer source environment thetaType .sfin
      prior reference encoding)
    (proposalDensity : Encoded.ChurchDensityAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) thetaType .prob proposal
      (constantReference thetaType reference) (Encoding.extend thetaType (inner := encoding)))
    (priorMeaning : Nonempty (Interpretation environment thetaType prior))
    (proposalMeaning : Nonempty (Interpretation (FirstOrderContext.cons thetaType environment)
      thetaType proposal))
    (innerMeaning : Nonempty (Interpretation (FirstOrderContext.cons thetaType environment)
      latentType inner))
    (evidence : Encoded.ChurchWeightedPopulationAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) latentType count inner
        (Encoding.extend thetaType (inner := encoding))) :
    Encoded.ChurchMarginalInvariantAnswer source thetaType environment
      (pmmhModel prior inner) encoding :=
  pseudoMarginal (referenceFinite := ⟨referenceFinite⟩) priorDensity proposalDensity
    ⟨collapseInterpretation (chosen priorMeaning) (chosen innerMeaning)⟩
    priorMeaning proposalMeaning (populationMass priorMeaning evidence)

end Template

end RePPL.Ag.Templates
