module

public import RePPL.Inference.MCMC.Invariant.Flux
public import RePPL.Inference.MCMC.Invariant.Bind
public import RePPL.Inference.SMC.Forms.PseudoMarginal
public import RePPL.Inference.Density.Law
public meta import RePPL.Inference.Core.Tactic.SiteFold
meta import Trust.Claim
public import RePPL.Inference.Weighted.ExactBridge

@[expose] public section

/-!
# PMMH's extended model at the law

PMMH runs Metropolis–Hastings on states `(θ, ŵ)`. Its target is the extended
model (`pmmhExtendedModel`), which draws `θ` from the prior and `ŵ` from an
estimator at `θ` and scores `ŵ`. Its proposal draws `θ'` from the parameter
proposal and a fresh `ŵ'` at `θ'` (`Code.pseudoMarginalProposal`).

Both laws have densities against one reference: the parameter reference
followed by the estimator's law at each parameter (`extendedReference`). The
target's density is `p(θ) ŵ` (`extendedModel_density`), and the proposal's
is `q(θ' | θ)` (`proposal_density`). The estimator's law cancels, because it
is part of the reference. This holds at any context and any parameter type.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Particle.PMMH

open Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type

section Code

variable {context : Ctx} {theta : Ty}

/-- Draw the extended state from the prior and the estimator at its parameter.
The estimator is the population program's mean; it remains an opaque hole. -/
def pmmhExtendedDraw (prior : context ⊢ Measure theta) (estimator : (context, theta) ⊢ Prob ℝ≥0) :
    context ⊢ Measure (theta × ℝ≥0) :=
  ch% do
    let parameter ← prior
    let estimate ← estimator
    return (parameter, estimate)

/-- Weight the extended draw by its estimate. The parameter marginal is the
model only after the separate unbiased-estimator certificate is applied. -/
def pmmhExtendedModel (prior : context ⊢ Measure theta) (estimator : (context, theta) ⊢ Prob ℝ≥0) :
    context ⊢ Measure (theta × ℝ≥0) :=
  ch% do
    let extended ← pmmhExtendedDraw prior estimator
    score extended.2
    return extended

/-- Read a value over `θ` at the state's parameter. -/
def stateSubstitution :
    RePPL.Ch.Syntax.Binding.Substitution (theta :: context)
      ((.product theta (.real .nonneg)) :: context)
  | _, .head => .fst (.var .head)
  | _, .tail boundVar => .var (.tail boundVar)

/-- Read the proposal density `q(θ' | θ)` at the proposed state's parameter,
over the current state's. -/
def transitionSubstitution :
    RePPL.Ch.Syntax.Binding.Substitution (theta :: theta :: context)
      ((.product theta (.real .nonneg)) :: (.product theta (.real .nonneg)) :: context)
  | _, .head => .fst (.var .head)
  | _, .tail .head => .fst (.var (.tail .head))
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

/-- The Hastings flux `q(θ' | θ) p(θ) ŵ` from the current state at
`.tail .head` to the proposed state at `.head`, from a prior density over `θ`
and a proposal density over `θ'` beside `θ`. -/
def extendedFlux (priorDensity : Val (theta :: context) (.real .nonneg))
    (proposalDensity : Val (theta :: theta :: context) (.real .nonneg)) :
    Val ((.product theta (.real .nonneg)) :: (.product theta (.real .nonneg)) :: context)
      (.real .all) :=
  let estimate : Val ((.product theta (.real .nonneg)) :: context) (.real .nonneg) :=
    ch% state ⊢ state.2
  let priorAt := priorDensity.subst stateSubstitution
  let target : Val ((.product theta (.real .nonneg)) :: context) (.real .nonneg) :=
    ch% priorAt * estimate
  let proposalAt := proposalDensity.subst transitionSubstitution
  let weighted := target.weaken (.product theta (.real .nonneg))
  ch% toReal (proposalAt * weighted)

end Code

section Law

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw)

/-- A law on parameters followed, at each parameter, by a law on auxiliary
values, as a law on pairs. -/
noncomputable def extendedReference {A B : Core.Law.QSpace} (reference : SFinite.Law A)
    (auxiliary : Hom A (SFinite.object B)) : SFinite.Law (Space.product A B) :=
  SFinite.bind reference
    (Hom.comp (SFinite.strength A B) (Space.pair (Hom.identity A) auxiliary))

/-- Reweighting the parameter law reweights the pairs at their parameter. -/
theorem weight_extendedReference {A B : Core.Law.QSpace} (density : Hom A SFinite.weightSpace)
    (reference : SFinite.Law A) (auxiliary : Hom A (SFinite.object B)) :
    extendedReference (SFinite.weight density reference) auxiliary =
      SFinite.weight (Hom.comp density (Space.first A B)) (extendedReference reference auxiliary) := by
  unfold extendedReference
  rw [SFinite.bind_weight, SFinite.weight_bind]
  refine SFinite.bind_congr rfl fun point => ?_
  change SFinite.scale (Space.product A B)
      (density point, SFinite.map (Space.pairLeft A B point) (auxiliary point)) =
    SFinite.weight (Hom.comp density (Space.first A B))
      (SFinite.map (Space.pairLeft A B point) (auxiliary point))
  have constant : Hom.comp (Hom.comp density (Space.first A B)) (Space.pairLeft A B point) =
      Hom.constant B SFinite.weightSpace (density point) :=
    Hom.ext fun _ => rfl
  rw [← SFinite.weight_natural, constant, SFinite.weight_const, SFinite.scale_natural]

variable {context : Ctx} {theta : Ty}

theorem extendedPair_safe :
    Safe (Code.ret ((Val.var Var.head.tail).pair (Val.var Var.head)) :
      Code ((.real .nonneg) :: theta :: context) .prob (.product theta (.real .nonneg)))
      Probability.Measure.Set.univ :=
  Safe.ret (Safe.pair (Safe.var _) (Safe.var _))

theorem extendedPair_law (value : (space theta).Carrier) (weight : (space (.real .nonneg)).Carrier)
    (point : (environment context).Carrier) :
    Laws.embed .prob (space (.product theta (.real .nonneg)))
        (meaning _ (extendedPair_safe (context := context) (theta := theta))
          (weight, value, point)) =
      SFinite.pure (space (.product theta (.real .nonneg))) (value, weight) := by
  rw [MCMC.Invariant.Bind.ret_law (Safe.pair (Safe.var _) (Safe.var _)),
    Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
  rfl

/-- The extended draw is the prior's law followed by the estimator's law at
each parameter. -/
theorem extendedDraw_law {prior : context ⊢ Measure theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (priorSafe : Safe prior Probability.Measure.Set.univ)
    (estimatorSafe : Safe estimator Probability.Measure.Set.univ)
    (drawSafe : Safe (pmmhExtendedDraw prior estimator) Probability.Measure.Set.univ)
    (point : (environment context).Carrier) :
    Laws.embed .sfin (space (.product theta (.real .nonneg)))
        (meaning (pmmhExtendedDraw prior estimator) drawSafe point) =
      extendedReference (Laws.embed .sfin (space theta) (meaning prior priorSafe point))
        (sectionLaw (Hom.comp (Laws.embed .prob (space (.real .nonneg)))
          (meaning estimator estimatorSafe)) point) := by
  have estimatorPairSafe := Safe.bind estimatorSafe (extendedPair_safe (context := context))
  unfold pmmhExtendedDraw
  erw [bind_embed_everywhere _ _ drawSafe priorSafe estimatorPairSafe]
  refine SFinite.bind_congr rfl fun value => ?_
  change Laws.embed .prob (space (.product theta (.real .nonneg)))
      (meaning _ estimatorPairSafe (value, point)) =
    SFinite.map (Space.pairLeft (space theta) (space (.real .nonneg)) value)
      (Laws.embed .prob (space (.real .nonneg)) (meaning estimator estimatorSafe (value, point)))
  erw [bind_embed_everywhere _ _ estimatorPairSafe estimatorSafe extendedPair_safe]
  refine SFinite.bind_congr rfl fun weight => ?_
  exact extendedPair_law value weight point

/-- The extended model is its draw weighted by the estimate it carries. -/
theorem extendedModel_law {prior : context ⊢ Measure theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (drawSafe : Safe (pmmhExtendedDraw prior estimator) Probability.Measure.Set.univ)
    (modelSafe : Safe (pmmhExtendedModel prior estimator) Probability.Measure.Set.univ)
    (point : (environment context).Carrier) :
    Laws.embed .sfin (space (.product theta (.real .nonneg)))
        (meaning (pmmhExtendedModel prior estimator) modelSafe point) =
      SFinite.weight
        (Hom.comp finiteWeight
          (Space.second (space theta) (space (.real .nonneg))))
        (Laws.embed .sfin (space (.product theta (.real .nonneg)))
          (meaning (pmmhExtendedDraw prior estimator) drawSafe point)) := by
  have keptSafe : Safe
      (Code.ret (Val.var Var.head.tail) :
        Code (.unit :: (.product theta (.real .nonneg)) :: context) .prob
          (.product theta (.real .nonneg)))
      Probability.Measure.Set.univ := Safe.ret (Safe.var _)
  have scoreSafe : Safe
      (Code.score (Val.var Var.head).snd :
        Code ((.product theta (.real .nonneg)) :: context) .sfin .unit)
      Probability.Measure.Set.univ :=
    Safe.score (Safe.projectSecond (Safe.var _))
  have weighSafe := Safe.bind scoreSafe keptSafe
  unfold pmmhExtendedModel
  erw [bind_embed_everywhere _ _ modelSafe drawSafe weighSafe]
  rw [SFinite.weight_apply]
  refine SFinite.bind_congr rfl fun state => ?_
  change Laws.embed (Grade.join .sfin .prob) (space (.product theta (.real .nonneg)))
      (meaning _ weighSafe (state, point)) = _
  rw [bind_embed_everywhere _ _ weighSafe scoreSafe keptSafe]
  change SFinite.bind (meaning (Code.score (Val.var Var.head).snd) scoreSafe (state, point)) _ = _
  rw [Ch.Meaning.Safe.Rules.score_apply _ scoreSafe (Safe.projectSecond (Safe.var _)),
    Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Safe.var _), Ch.Meaning.Safe.Values.var_apply,
    Ch.Meaning.Space.Primitive.scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  change SFinite.scale _ (_, Laws.embed .prob (space (.product theta (.real .nonneg)))
      (meaning _ keptSafe ((), state, point))) = _
  rw [MCMC.Invariant.Bind.ret_law (Safe.var _) keptSafe, Ch.Meaning.Safe.Values.var_apply]
  rfl

/-- The extended proposal is the parameter proposal's law at the current
parameter, followed by the estimator's law at each proposed parameter. -/
theorem proposal_law {proposal : (context, theta) ⊢ Prob theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (proposalSafe : Safe proposal Probability.Measure.Set.univ)
    (estimatorSafe : Safe estimator Probability.Measure.Set.univ)
    (safe : Safe (Code.pseudoMarginalProposal proposal estimator) Probability.Measure.Set.univ)
    (state : (space (.product theta (.real .nonneg))).Carrier)
    (point : (environment context).Carrier) :
    Laws.embed .prob (space (.product theta (.real .nonneg)))
        (meaning (Code.pseudoMarginalProposal proposal estimator) safe (state, point)) =
      extendedReference
        (Laws.embed .prob (space theta) (meaning proposal proposalSafe (state.1, point)))
        (sectionLaw (Hom.comp (Laws.embed .prob (space (.real .nonneg)))
          (meaning estimator estimatorSafe)) point) := by
  have currentSafe : Safe
      (Code.ret (Val.var Var.head).fst :
        Code ((.product theta (.real .nonneg)) :: context) .prob theta)
      Probability.Measure.Set.univ :=
    Safe.ret (Safe.projectFirst (Safe.var _))
  have proposedSafe := Safe.rename proposal
    (Binding.Renaming.lift (Binding.Renaming.weaken (.product theta (.real .nonneg)))) proposalSafe
  have estimateSafe := Safe.rename _ (Binding.Renaming.lift (Binding.Renaming.weaken theta))
    (Safe.rename estimator
      (Binding.Renaming.lift (Binding.Renaming.weaken (.product theta (.real .nonneg))))
      estimatorSafe)
  have innerSafe := Safe.bind estimateSafe
    (extendedPair_safe (context := theta :: (.product theta (.real .nonneg)) :: context))
  have restSafe := Safe.bind proposedSafe innerSafe
  have first : meaning (context := (.product theta (.real .nonneg)) :: context)
      ((Val.var Var.head).fst : Val ((.product theta (.real .nonneg)) :: context) theta)
      (Safe.projectFirst (Safe.var _)) (state, point) = state.1 := by
    rw [Ch.Meaning.Safe.Rules.projectFirst_apply _ _ (Safe.var _), Ch.Meaning.Safe.Values.var_apply]
    rfl
  unfold Code.pseudoMarginalProposal
  erw [bind_embed_everywhere _ _ safe currentSafe restSafe,
    MCMC.Invariant.Bind.ret_law (Safe.projectFirst (Safe.var _)) currentSafe, first,
    SFinite.pure_bind]
  change Laws.embed .prob (space (.product theta (.real .nonneg)))
    (meaning _ restSafe (state.1, state, point)) = _
  erw [bind_embed_everywhere _ _ restSafe proposedSafe innerSafe]
  refine SFinite.bind_congr ?_ fun proposed => ?_
  · exact congrArg (Laws.embed .prob (space theta))
      (rename_at proposal proposalSafe _ proposedSafe (state.1, state, point) (state.1, point)
        fun boundVar => by rcases boundVar with _ | boundVar <;> rfl)
  · change Laws.embed .prob (space (.product theta (.real .nonneg)))
        (meaning _ innerSafe (proposed, state.1, state, point)) =
      SFinite.map (Space.pairLeft (space theta) (space (.real .nonneg)) proposed)
        (Laws.embed .prob (space (.real .nonneg))
          (meaning estimator estimatorSafe (proposed, point)))
    erw [bind_embed_everywhere _ _ innerSafe estimateSafe extendedPair_safe]
    refine SFinite.bind_congr ?_ fun weight => extendedPair_law proposed weight _
    exact congrArg (Laws.embed .prob (space (.real .nonneg)))
      ((rename_at _ (Safe.rename _ _ estimatorSafe) _ estimateSafe
          (proposed, state.1, state, point) (proposed, state, point)
          fun boundVar => by rcases boundVar with _ | boundVar <;> rfl).trans
        (rename_at estimator estimatorSafe
          (Binding.Renaming.lift (Binding.Renaming.weaken (.product theta (.real .nonneg)))) _
          ((proposed, state, point) :
            (environment (theta :: (.product theta (.real .nonneg)) :: context)).Carrier)
          ((proposed, point) : (environment (theta :: context)).Carrier)
          fun boundVar => by rcases boundVar with _ | boundVar <;> rfl))

theorem stateSubstitution_safe {ty : Ty}
    (boundVar : Var (theta :: context) ty) :
    Safe (stateSubstitution (context := context) (theta := theta) boundVar)
      Probability.Measure.Set.univ := by
  rcases boundVar with _ | boundVar
  · exact Safe.projectFirst (Safe.var _)
  · exact Safe.var _

theorem transitionSubstitution_safe {ty : Ty}
    (boundVar : Var (theta :: theta :: context) ty) :
    Safe (transitionSubstitution (context := context) (theta := theta) boundVar)
      Probability.Measure.Set.univ := by
  rcases boundVar with _ | _ | boundVar
  · exact Safe.projectFirst (Safe.var _)
  · exact Safe.projectFirst (Safe.var _)
  · exact Safe.var _

theorem extendedFlux_safe {priorDensity : Val (theta :: context) (.real .nonneg)}
    {proposalDensity : Val (theta :: theta :: context) (.real .nonneg)}
    (priorSafe : Safe priorDensity Probability.Measure.Set.univ)
    (proposalSafe : Safe proposalDensity Probability.Measure.Set.univ) :
    Safe (extendedFlux priorDensity proposalDensity) Probability.Measure.Set.univ :=
  Safe.unary _ (Safe.binary _
    (Safe.subst _ _ transitionSubstitution_safe proposalSafe)
    (Safe.rename _ _ (Safe.binary _ (Safe.subst _ _ stateSubstitution_safe priorSafe)
      (Safe.projectSecond (Safe.var _)))))

/-- The flux at a proposed and a current state is the real `q(θ' | θ) p(θ) ŵ`. -/
theorem extendedFlux_val {priorDensity : Val (theta :: context) (.real .nonneg)}
    {proposalDensity : Val (theta :: theta :: context) (.real .nonneg)}
    (priorSafe : Safe priorDensity Probability.Measure.Set.univ)
    (proposalSafe : Safe proposalDensity Probability.Measure.Set.univ)
    (fluxSafe : Safe (extendedFlux priorDensity proposalDensity) Probability.Measure.Set.univ)
    (proposed current : (space (.product theta (.real .nonneg))).Carrier)
    (point : (environment context).Carrier) :
    (meaning (extendedFlux priorDensity proposalDensity) fluxSafe (proposed, current, point)).val =
      Real.NNReal.toReal (Real.NNReal.mul
        (meaning proposalDensity proposalSafe (proposed.1, current.1, point))
        (Real.NNReal.mul (meaning priorDensity priorSafe (current.1, point)) current.2)) := by
  have proposalAtSafe := Safe.subst _ _ transitionSubstitution_safe proposalSafe
  have priorAtSafe := Safe.subst _ _ stateSubstitution_safe priorSafe
  have targetSafe := Safe.binary (Syntax.Core.BinaryOp.mul rfl) priorAtSafe
    (Safe.projectSecond (Safe.var (context := (.product theta (.real .nonneg)) :: context) .head))
  have weightedSafe : Safe
      ((Val.mul rfl (priorDensity.subst stateSubstitution) (Val.var Var.head).snd :
          Val ((.product theta (.real .nonneg)) :: context) (.real .nonneg)).weaken
        (.product theta (.real .nonneg)))
      Probability.Measure.Set.univ :=
    Safe.rename _ _ targetSafe
  have proposalAt := subst_at proposalDensity proposalSafe transitionSubstitution
    transitionSubstitution_safe proposalAtSafe (proposed, current, point)
    (proposed.1, current.1, point) fun boundVar => by
      rcases boundVar with _ | _ | boundVar
      · exact (Ch.Meaning.Safe.Rules.projectFirst_apply (Phrase.var Var.head) _ (Safe.var _)
          _).trans (congrArg Prod.fst (Ch.Meaning.Safe.Values.var_apply _ _ _))
      · exact (Ch.Meaning.Safe.Rules.projectFirst_apply (Phrase.var Var.head.tail) _ (Safe.var _)
          _).trans (congrArg Prod.fst (Ch.Meaning.Safe.Values.var_apply _ _ _))
      · exact Ch.Meaning.Safe.Values.var_apply _ _ _
  have priorAt := subst_at priorDensity priorSafe stateSubstitution stateSubstitution_safe
    priorAtSafe (current, point) (current.1, point) fun boundVar => by
      rcases boundVar with _ | boundVar
      · exact (Ch.Meaning.Safe.Rules.projectFirst_apply (Phrase.var Var.head) _ (Safe.var _)
          _).trans (congrArg Prod.fst (Ch.Meaning.Safe.Values.var_apply _ _ _))
      · exact Ch.Meaning.Safe.Values.var_apply _ _ _
  have weightedAt := Ch.Meaning.Safe.Meaning.weaken _ targetSafe weightedSafe proposed
    (current, point)
  unfold extendedFlux
  dsimp only
  erw [Ch.Meaning.Safe.Values.unary_apply _ _ _
      (Safe.binary _ proposalAtSafe weightedSafe),
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _ proposalAtSafe weightedSafe, proposalAt,
    weightedAt, Ch.Meaning.Safe.Values.binary_apply _ _ _ _ priorAtSafe
      (Safe.projectSecond (Safe.var _)), priorAt,
    Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Safe.var _), Ch.Meaning.Safe.Values.var_apply]
  rfl

/-- The flux at a proposed and a current state is `q(θ' | θ) p(θ) ŵ`. -/
theorem extendedFlux_apply {priorDensity : Val (theta :: context) (.real .nonneg)}
    {proposalDensity : Val (theta :: theta :: context) (.real .nonneg)}
    (priorSafe : Safe priorDensity Probability.Measure.Set.univ)
    (proposalSafe : Safe proposalDensity Probability.Measure.Set.univ)
    (fluxSafe : Safe (extendedFlux priorDensity proposalDensity) Probability.Measure.Set.univ)
    (proposed current : (space (.product theta (.real .nonneg))).Carrier)
    (point : (environment context).Carrier) :
    Real.ENNReal.ofReal (meaning (extendedFlux priorDensity proposalDensity) fluxSafe
        (proposed, current, point)).val =
      Real.ENNReal.mul
        (finiteWeight (meaning proposalDensity proposalSafe (proposed.1, current.1, point)))
        (Real.ENNReal.mul (finiteWeight (meaning priorDensity priorSafe (current.1, point)))
          (finiteWeight current.2)) := by
  rw [extendedFlux_val priorSafe proposalSafe fluxSafe]
  exact Real.ENNReal.ofReal_toReal_finite _

theorem pseudoMarginalProposal_safe {proposal : (context, theta) ⊢ Prob theta}
    {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (proposalSafe : Safe proposal Probability.Measure.Set.univ)
    (estimatorSafe : Safe estimator Probability.Measure.Set.univ) :
    Safe (Code.pseudoMarginalProposal proposal estimator) Probability.Measure.Set.univ :=
  Safe.bind (Safe.ret (Safe.projectFirst (Safe.var _)))
    (Safe.bind (Safe.rename _ _ proposalSafe)
      (Safe.bind (Safe.rename _ _ (Safe.rename _ _ estimatorSafe)) extendedPair_safe))

/-- The Metropolis acceptance of a real flux is at most one. -/
theorem fluxAccept_le_one {S : Core.Law.QSpace}
    (flux : Hom (Space.product S S) (space (.real .all))) (pair : S.Carrier × S.Carrier) :
    Real.ENNReal.le (MCMC.Invariant.Flux.fluxAccept flux pair) Real.ENNReal.one :=
  Probability.Inference.involutiveAccept_le_one (fun pair => (pair.2, pair.1))
    (fun pair => (flux pair).val) pair

/-- PMMH's extended invariance at the law. The flux step on states `(θ, ŵ)`,
which proposes `θ'` and a fresh estimate at it and takes the Hastings test
with the flux `q(θ' | θ) p(θ) ŵ`, leaves the extended model invariant at
every encoded environment. Its premises are a density of the prior against a
reference and a density of the parameter proposal against the same
reference. The estimator is any probability code over `θ`; its law is part of
the extended reference and cancels. -/
@[macro_inline, trust_claim] def pmmhExtendedInvariantAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {reference : X.Carrier → SFinite.Law (space theta)}
    {prior : context ⊢ Measure theta} {proposal : (context, theta) ⊢ Prob theta}
    (priorDensity : Core.Law.LawAnswer
      (Density.Law.densityAt encode theta reference) prior)
    (proposalDensity : Core.Law.LawAnswer
      (Density.Law.densityAt (Weighted.Law.extendEncoding theta encode) theta
        fun parameter => reference parameter.2) proposal)
    (estimator : (context, theta) ⊢ Prob ℝ≥0)
    (estimatorSafe : Safe estimator Probability.Measure.Set.univ := by derive) :
    Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt encode (.product theta (.real .nonneg)))
      (pmmhExtendedModel prior estimator) where
  exhibit := Code.fluxStep (Code.pseudoMarginalProposal proposal estimator)
    (extendedFlux priorDensity.exhibit.value proposalDensity.exhibit.value)
  holds := by
    obtain ⟨_, (priorWitness : Hom (Space.product (space theta) X) SFinite.weightSpace),
      ⟨priorSafe, rfl⟩, priorSatisfied, priorRealizes⟩ := priorDensity.holds
    obtain ⟨_, (proposalWitness : Hom (Space.product (space theta)
        (Space.product (space theta) X)) SFinite.weightSpace),
      ⟨proposalSafe, rfl⟩, proposalSatisfied, proposalRealizes⟩ := proposalDensity.holds
    have drawSafe : Safe (pmmhExtendedDraw prior estimator) Probability.Measure.Set.univ :=
      Safe.bind priorSafe (Safe.bind estimatorSafe extendedPair_safe)
    have modelSafe : Safe (pmmhExtendedModel prior estimator) Probability.Measure.Set.univ :=
      Safe.bind drawSafe
        (Safe.bind (Safe.score (Safe.projectSecond (Safe.var _))) (Safe.ret (Safe.var _)))
    have movesSafe := pseudoMarginalProposal_safe proposalSafe estimatorSafe
    have fluxSafe := extendedFlux_safe priorDensity.exhibit.safe proposalDensity.exhibit.safe
    have stepSafe : Safe (Code.fluxStep (Code.pseudoMarginalProposal proposal estimator)
        (extendedFlux priorDensity.exhibit.value proposalDensity.exhibit.value))
        Probability.Measure.Set.univ :=
      Safe.bind movesSafe (MCMC.Invariant.Flux.drawMove_safe fluxSafe)
    refine ⟨_, _, Core.Law.lawDenotation _ modelSafe, fun x => ?_, ⟨stepSafe, rfl⟩⟩
    let estimates := sectionLaw (Hom.comp (Laws.embed .prob (space (.real .nonneg)))
      (meaning estimator estimatorSafe)) (encode x)
    let extended := extendedReference (reference x) estimates
    let target : Hom (space (.product theta (.real .nonneg))) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul
        (Space.pair
          (Hom.comp (Density.Law.sectionWeight priorWitness x)
            (Space.first (space theta) (space (.real .nonneg))))
          (Hom.comp finiteWeight (Space.second (space theta) (space (.real .nonneg)))))
    let density : Hom (Space.product (space (.product theta (.real .nonneg)))
        (space (.product theta (.real .nonneg)))) SFinite.weightSpace :=
      Hom.comp proposalWitness
        (Space.pair
          (Hom.comp (Space.first (space theta) (space (.real .nonneg)))
            (Space.second (space (.product theta (.real .nonneg)))
              (space (.product theta (.real .nonneg)))))
          (Space.pair
            (Hom.comp (Space.first (space theta) (space (.real .nonneg)))
              (Space.first (space (.product theta (.real .nonneg)))
                (space (.product theta (.real .nonneg)))))
            (Hom.constant _ X x)))
    have modelLaw : Laws.embed .sfin (space (.product theta (.real .nonneg)))
        (meaning (pmmhExtendedModel prior estimator) modelSafe (encode x)) =
        SFinite.weight target extended := by
      rw [extendedModel_law drawSafe modelSafe, extendedDraw_law priorSafe estimatorSafe drawSafe]
      erw [priorSatisfied x]
      rw [weight_extendedReference, SFinite.weight_weight]
    have flux : ∀ proposed current : (space (.product theta (.real .nonneg))).Carrier,
        Real.ENNReal.ofReal
            (MCMC.Invariant.Flux.fluxSection _ fluxSafe (encode x) (current, proposed)).val =
          SFinite.fluxDensity target density (current, proposed) := by
      intro proposed current
      refine (extendedFlux_apply priorDensity.exhibit.safe proposalDensity.exhibit.safe fluxSafe
        proposed current (encode x)).trans ?_
      change _ = Real.ENNReal.mul (proposalWitness (proposed.1, current.1, x))
        (Real.ENNReal.mul (priorWitness (current.1, x)) (finiteWeight current.2))
      rw [← priorRealizes x current.1, ← proposalRealizes (current.1, x) proposed.1]
      rfl
    change SFinite.bind (Laws.embed .sfin (space (.product theta (.real .nonneg)))
        (meaning (pmmhExtendedModel prior estimator) modelSafe (encode x)))
      (sectionLaw (Hom.comp (Laws.embed .prob (space (.product theta (.real .nonneg))))
        (meaning _ stepSafe)) (encode x)) =
      Laws.embed .sfin (space (.product theta (.real .nonneg)))
        (meaning (pmmhExtendedModel prior estimator) modelSafe (encode x))
    rw [MCMC.Invariant.Flux.fluxStep_sectionLaw _ _ movesSafe fluxSafe stepSafe, modelLaw]
    refine SFinite.metropolisHastings_invariant_of_density extended target density
      (sectionLaw (Hom.comp (Laws.embed .prob (space (.product theta (.real .nonneg))))
        (meaning _ movesSafe)) (encode x))
      (MCMC.Invariant.Flux.fluxAccept
        (MCMC.Invariant.Flux.fluxSection _ fluxSafe (encode x)))
      (fun state => ?_) (fun first second => ?_) (fun state => ?_) (fun pair => ?_)
    · change Laws.embed .prob (space (.product theta (.real .nonneg)))
        (meaning _ movesSafe (state, encode x)) = _
      rw [proposal_law proposalSafe estimatorSafe movesSafe]
      erw [proposalSatisfied (state.1, x)]
      rw [weight_extendedReference]
      rfl
    · have balance := Probability.Inference.involutiveAccept_balanced
        (fun pair : (space (.product theta (.real .nonneg))).Carrier ×
          (space (.product theta (.real .nonneg))).Carrier => (pair.2, pair.1)) (fun _ => rfl)
        (fun pair => (MCMC.Invariant.Flux.fluxSection _ fluxSafe (encode x) pair).val)
        (first, second)
      rw [flux second first, flux first second] at balance
      exact balance
    · exact (meaning _ movesSafe (state, encode x)).val.property
    · exact fluxAccept_le_one _ pair

end Law

end RePPL.Inference.SMC.Particle.PMMH
