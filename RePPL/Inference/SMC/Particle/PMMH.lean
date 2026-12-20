module
public import RePPL.Api
meta import Trust.Claim
public meta import RePPL.Inference.Core.Tactic.SiteFold

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.SMC.SMCP3
public import RePPL.Inference.Weighted.Estimators.Collapsed
public import RePPL.Inference.SMC.Invariant.Marginal
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.SMC.Particle.PMMH.Extended
public import RePPL.Inference.SMC.WeightedMass

@[expose] public section

/-! # PMMH with an SMC evidence premise

Particle marginal Metropolis–Hastings samples a parameter `θ` from the model
`bind prior inner`, whose law at `θ` is the prior weighted by the mass of the
inner model at `θ`. The chain's state is `θ` and an estimate `ŵ` of that mass.
One step proposes `θ'` from `q(θ, ·)`, runs a sampler for the inner model at
`θ'` to get a fresh `ŵ'`, and takes the Hastings test with the flux
`F((θ, ŵ), (θ', ŵ')) = q(θ, θ') p(θ) ŵ`, where `p` is the prior's density.

`pmmhAt` is the rule, at any encoding and any parameter and latent types. Its
premises are law answers about code:
- the prior's density against a reference, and the proposal's density against
  the same reference beside each current `θ`;
- a weighted population for the inner model beside each `θ`. Its exhibit is the
  population program at `θ`; the step reads the population's mean weight as
  `ŵ`.

The answer is marginal invariance at the law
(`Requests.Invariant.Marginal.marginalInvariantAt`), composed from two facts.
The flux step leaves the extended model, which draws `θ` from the prior and `ŵ`
from the estimator and scores `ŵ`, invariant (`pmmhExtendedInvariantAt`). The
extended model's `θ` marginal is the collapsed model wherever the estimator is
an unbiased estimate of the inner model's mass (`extended_marginal`,
`pseudoMarginalAt`). The population answer is read only through its contract:
its mean weight estimates that mass (`Estimation.WeightedMass.ofPopulationAt`).
It never unfolds the filter's code.

`pmmh` takes the encoded answers that `derive` and `smc` deliver and reads each
at the law.

"The model at `θ`" is not a separate transformation here. The model is written
`bind prior inner`, and `inner` is already a program under the `θ` binder. A
population answer for `inner` beside `θ` is the SMC for the model at `θ`.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Particle.PMMH

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Inference.Exact.Requests RePPL.Inference.SMC.Forms.PseudoMarginal RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space

/-! ### The model -/

section Code

variable {context : Ctx} {theta latent : Ty}

/-- The model over `θ`: draw `θ` from the prior, run the inner model at `θ`, and
return `θ`. Its law is the prior weighted by the inner model's mass at `θ`. It is
the collapse of `inner` under `prior`, spelled once. -/
abbrev pmmhModel (prior : context ⊢ Measure theta) (inner : (context, theta) ⊢ Measure latent) :
    context ⊢ Measure theta :=
  Weighted.Estimators.Collapsed.Code.collapse prior inner

end Code

/-! ### The request -/

section Request

variable {α : Type} (source : Space α) {context : Ctx} (environment : FirstOrderContext context)
  {theta : Ty}

/-- A PMMH chain for a model over `θ`: Church code on the state `(θ, ŵ)` that
fixes, at every parameter, a law on states whose `θ` marginal is the model's
law (`Requests.Invariant.Marginal.marginalInvariantAt`). -/
abbrev Encoded.ChurchMarginalInvariantAnswer {grade : Grade} (model : Code context grade theta)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    (SMC.Invariant.Marginal.marginalInvariantAt (lawEncoding encoding.measurable) theta
      (.real .nonneg))
    model

end Request

section Marginal

open Probability.QuasiBorel Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

variable {context : Ctx} {theta latent : Ty}

/-- The extended model's first marginal is the collapsed model, at an
environment where the estimator's mean at every `θ` is the inner model's mass:
both are the prior bound to `θ ↦ (draw ŵ; score ŵ; return θ)`, the first by
construction and the second because scoring the estimate has the law of
discarding the inner model (`RePPL.Inference.Weighted.Estimation.Mass.estimate_score`). -/
theorem extended_marginal {prior : context ⊢ Measure theta}
    {inner : (context, theta) ⊢ Measure latent} {estimator : (context, theta) ⊢ Prob ℝ≥0}
    (priorSafe : Meaning.Safe prior Probability.Measure.Set.univ)
    (innerSafe : Meaning.Safe inner Probability.Measure.Set.univ)
    (estimatorSafe : Meaning.Safe estimator Probability.Measure.Set.univ)
    (extendedSafe : Meaning.Safe (pmmhExtendedModel prior estimator) Probability.Measure.Set.univ)
    (modelSafe : Meaning.Safe (pmmhModel prior inner) Probability.Measure.Set.univ)
    (point : (environment context).Carrier)
    (estimates : RePPL.Inference.Weighted.Estimation.Mass.EstimatesMass
      (Hom.comp (Hom.comp (Laws.embed .sfin (space latent)) (meaning inner innerSafe))
        (Space.pair (Hom.identity (space theta)) (Hom.constant (space theta) _ point)))
      (Hom.comp (meaning estimator estimatorSafe)
        (Space.pair (Hom.identity (space theta)) (Hom.constant (space theta) _ point)))) :
    SFinite.map (Space.first (space theta) (space (.real .nonneg)))
        (Laws.embed .sfin (space (.product theta (.real .nonneg)))
          (meaning (pmmhExtendedModel prior estimator) extendedSafe point)) =
      Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space theta)
        (meaning (pmmhModel prior inner) modelSafe point) := by
  have pairSafe : Meaning.Safe
      (Code.ret ((Val.var Var.head.tail).pair (Val.var Var.head)) :
        Code ((.real .nonneg) :: theta :: context) .prob (.product theta (.real .nonneg)))
      Probability.Measure.Set.univ :=
    Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) (Meaning.Safe.var _))
  have keptSafe : Meaning.Safe
      (Code.ret (Val.var Var.head.tail) :
        Code (.unit :: (.product theta (.real .nonneg)) :: context) .prob
          (.product theta (.real .nonneg)))
      Probability.Measure.Set.univ := Meaning.Safe.ret (Meaning.Safe.var _)
  have scoreSafe : Meaning.Safe
      (Code.score (Val.var Var.head).snd :
        Code ((.product theta (.real .nonneg)) :: context) .sfin .unit)
      Probability.Measure.Set.univ :=
    Meaning.Safe.score (Meaning.Safe.projectSecond (Meaning.Safe.var _))
  have returnSafe : Meaning.Safe
      (Code.ret (Val.var Var.head.tail) : Code (latent :: theta :: context) .prob theta)
      Probability.Measure.Set.univ := Meaning.Safe.ret (Meaning.Safe.var _)
  have estimatorPairSafe := Meaning.Safe.bind estimatorSafe pairSafe
  have drawSafe := Meaning.Safe.bind priorSafe estimatorPairSafe
  have weighSafe := Meaning.Safe.bind scoreSafe keptSafe
  have innerReturnSafe := Meaning.Safe.bind innerSafe returnSafe
  have extendedLaw := bind_embed_everywhere _ _ extendedSafe drawSafe weighSafe point
  have drawLaw := bind_embed_everywhere _ _ drawSafe priorSafe estimatorPairSafe point
  have modelLaw := bind_embed_everywhere _ _ modelSafe priorSafe innerReturnSafe point
  refine (congrArg (SFinite.map (Space.first (space theta) (space (.real .nonneg)))) extendedLaw).trans
    (Eq.trans ?_ modelLaw.symm)
  rw [SFinite.map_bind]
  refine (congrArg (fun law => SFinite.bind law _) drawLaw).trans ?_
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  have estimatorLaw :=
    bind_embed_everywhere _ _ estimatorPairSafe estimatorSafe pairSafe (value, point)
  have innerLaw := bind_embed_everywhere _ _ innerReturnSafe innerSafe returnSafe (value, point)
  refine (congrArg (fun law => SFinite.bind law _) estimatorLaw).trans (Eq.trans ?_ innerLaw.symm)
  let kept : Hom (space .unit) (SFinite.object (space theta)) :=
    Hom.constant (space .unit) (SFinite.object (space theta)) (SFinite.pure (space theta) value)
  have returned : SFinite.bind (Laws.embed .sfin (space latent) (meaning inner innerSafe (value, point)))
        (Hom.comp (Laws.embed .prob (space theta))
          (Hom.comp (meaning (Code.ret (Val.var Var.head.tail)) returnSafe)
            (Space.pair (Hom.identity (space latent))
              (Hom.constant (space latent) (environment (theta :: context)) (value, point))))) =
      SFinite.bind (RePPL.Inference.Weighted.Estimation.Mass.discardLaw
          (Hom.comp (Hom.comp (Laws.embed .sfin (space latent)) (meaning inner innerSafe))
            (Space.pair (Hom.identity (space theta)) (Hom.constant (space theta) _ point)))
          value) kept := by
    rw [RePPL.Inference.Weighted.Estimation.Mass.discardLaw, Hom.comp_apply, SFinite.bind_map]
    exact SFinite.bind_congr rfl fun _ =>
      (MCMC.Invariant.Bind.ret_law (Meaning.Safe.var _) returnSafe _).trans
        (congrArg (SFinite.pure (space theta)) (Ch.Meaning.Safe.Values.var_apply _ _ _))
  rw [returned, RePPL.Inference.Weighted.Estimation.Mass.estimate_score estimates value, SFinite.bind_assoc,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun weight => ?_
  have pairLaw : Laws.embed .prob (space (.product theta (.real .nonneg)))
        (meaning _ pairSafe (weight, value, point)) =
      SFinite.pure (space (.product theta (.real .nonneg))) (value, weight) := by
    rw [MCMC.Invariant.Bind.ret_law
        (Meaning.Safe.pair (Meaning.Safe.var _) (Meaning.Safe.var _)) pairSafe,
      Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Meaning.Safe.var _) (Meaning.Safe.var _),
      Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
    rfl
  have weighLaw := bind_embed_everywhere _ _ weighSafe scoreSafe keptSafe ((value, weight), point)
  have scored : meaning (Code.score (Val.var Var.head).snd) scoreSafe ((value, weight), point) =
      Ch.Meaning.Space.Primitive.scoreValue weight := by
    rw [Ch.Meaning.Safe.Rules.score_apply _ scoreSafe
        (Meaning.Safe.projectSecond (Meaning.Safe.var _)),
      Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Meaning.Safe.var _),
      Ch.Meaning.Safe.Values.var_apply]
    rfl
  change SFinite.bind (Laws.embed .prob (space (.product theta (.real .nonneg)))
    (meaning _ pairSafe (weight, value, point))) _ =
    SFinite.bind (Ch.Meaning.Space.Primitive.scoreValue weight) kept
  rw [pairLaw, SFinite.pure_bind]
  change SFinite.map _ (Laws.embed (Grade.join .sfin .prob) (space (.product theta (.real .nonneg)))
    (meaning _ weighSafe ((value, weight), point))) = _
  rw [weighLaw, SFinite.map_bind]
  change SFinite.bind (meaning (Code.score (Val.var Var.head).snd) scoreSafe ((value, weight), point)) _ = _
  rw [scored]
  refine SFinite.bind_congr rfl fun discarded => ?_
  change SFinite.map _ (Laws.embed .prob (space (.product theta (.real .nonneg)))
    (meaning _ keptSafe (discarded, (value, weight), point))) =
    SFinite.pure (space theta) value
  rw [MCMC.Invariant.Bind.ret_law (Meaning.Safe.var _) keptSafe, Ch.Meaning.Safe.Values.var_apply,
    SFinite.map_pure]
  rfl

/-- PSEUDO-MARGINAL. A kernel invariant for the extended model, which draws `θ`
from the prior and `ŵ` from an estimator and scores `ŵ`, answers marginal
invariance for the collapsed model `bind prior inner` when the estimator is an
unbiased estimate of the inner model's mass at every `θ` beside the encoded
environments. The code is the invariant kernel's. -/
@[macro_inline, algorithm, trust_claim] def pseudoMarginalAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {prior : context ⊢ Measure theta}
    {inner : (context, theta) ⊢ Measure latent}
    (estimate : Weighted.LawEstimate.MassEstimateAnswer
      (Weighted.Law.extendEncoding theta encode) inner)
    (invariant : Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt encode (.product theta (.real .nonneg)))
      (pmmhExtendedModel prior estimate.exhibit))
    (priorSafe : Meaning.Safe prior Probability.Measure.Set.univ := by derive) :
    Core.Law.LawAnswer
      (SMC.Invariant.Marginal.marginalInvariantAt encode theta (.real .nonneg))
      (pmmhModel prior inner) :=
  SMC.Invariant.Marginal.marginalAt invariant
    (fun modelSafe extendedSafe x => by
      obtain ⟨_, _, ⟨innerSafe, rfl⟩, satisfied, estimatorSafe, rfl⟩ := estimate.holds
      have estimates := (Weighted.LawEstimate.massEstimate_sat _ _ _).mp
        ((Core.Request.pullback_sat _ _ _ _).mp satisfied)
      exact extended_marginal priorSafe innerSafe estimatorSafe extendedSafe modelSafe (encode x)
        fun value => estimates (value, x))
    (by
      obtain ⟨_, _, ⟨innerSafe, _⟩, _⟩ := estimate.holds
      exact Meaning.Safe.bind priorSafe
        (Meaning.Safe.bind innerSafe (Meaning.Safe.ret (Meaning.Safe.var _))))

end Marginal

/-! ### The rule -/

section Rule

open Probability.QuasiBorel Ch.Meaning.Space.Types

variable {context : Ctx} {theta latent : Ty}

/-- Law-level Particle Marginal Metropolis-Hastings (PMMH) rule for hierarchical
models `pmmhModel prior inner`: constructs a marginally target-invariant Markov
kernel on `(θ, ŵ)` (where `ŵ` is the unbiased mean particle weight of a
`count`-particle population for `inner` at `θ`) whose `θ`-marginal leaves the
posterior over `θ` invariant, at any parameter encoding and unrestricted types.

Produces three law-level subrequest premises: `priorDensity` against
`reference`, `proposalDensity` against the same `reference`, and a
`count`-particle `weightedPopulationAt` answer for `inner` at every `θ`.

Underlying law-level rule wrapped by `pmmh`. Surface scripts invoke
`apply_rule pmmh` with encoded `Density` and `WeightedSampler (count := n)`
premises. -/
@[api rules, macro_inline] def pmmhAt {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {count : Nat} [NeZero count] {reference : X.Carrier → SFinite.Law (space theta)}
    {prior : context ⊢ Measure theta} {inner : (context, theta) ⊢ Measure latent}
    {proposal : (context, theta) ⊢ Prob theta}
    (priorDensity : Core.Law.LawAnswer
      (Density.Law.densityAt encode theta reference) prior)
    (proposalDensity : Core.Law.LawAnswer
      (Density.Law.densityAt (Weighted.Law.extendEncoding theta encode) theta
        fun point => reference point.2) proposal)
    (population : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt
        (Weighted.Law.extendEncoding theta encode) latent count) inner) :
    Core.Law.LawAnswer
      (SMC.Invariant.Marginal.marginalInvariantAt encode theta (.real .nonneg))
      (pmmhModel prior inner) :=
  pseudoMarginalAt (SMC.WeightedMass.ofPopulationAt count population)
    (pmmhExtendedInvariantAt priorDensity proposalDensity
      (SMC.WeightedMass.ofPopulationAt count population).exhibit
      (by
        obtain ⟨_, _, _, _, populationSafe, _⟩ := population.holds
        exact SMC.WeightedMass.meanWeightProgram_safe count populationSafe))
    (by
      obtain ⟨_, _, ⟨priorSafe, _⟩, _⟩ := priorDensity.holds
      exact priorSafe)

end Rule

/-! ### Encoded premises -/

section Encoded

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {theta latent : Ty} {thetaType : FirstOrder theta}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {count : Nat} [NeZero count] {encoding : Encoding source environment}

/-- The law of a program, read as a reference, is s-finite. -/
noncomputable def programReferenceFinite {grade : Grade} {program : Code context grade theta}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment thetaType program) :
    Kernel.IsSFinite (reading.kernel.precomp encode measurable) :=
  reading.kernel_isSFinite.precomp encode measurable

/-- Particle Marginal Metropolis-Hastings (PMMH) rule for encoded hierarchical
models `pmmhModel prior inner`: proposes `θ' ← proposal θ`, estimates the
marginal likelihood `ŵ'` using a `count`-particle weighted population for
`inner` at `θ'`, and applies the pseudo-marginal Metropolis-Hastings test on
`(θ, ŵ)`, delivering a `ChurchMarginalInvariantAnswer` whose `θ`-marginal
leaves `pmmhModel prior inner` invariant.

Requires `Kernel.IsSFinite reference`, exact `ChurchDensityAnswer` premises for
`prior` and `proposal` against `reference`, and a `WeightedPopulationAnswer`
premise `evidence` (such as an `smc` or `runSMC` filter) for `inner` over `θ`.

Surface usage inside a marginal-invariant `request` script:
`apply_rule pmmh (proposal := ...) (evidence := ...)`, pairing `derive` for
densities with `smc` for the inner particle filter. -/
@[api rules, macro_inline] def pmmh {prior : context ⊢ Measure theta}
    {inner : (context, theta) ⊢ Measure latent} {proposal : (context, theta) ⊢ Prob theta}
    {reference : Kernel source thetaType.space} (referenceFinite : Kernel.IsSFinite reference)
    (priorDensity : Exact.Encoded.ChurchDensityAnswer source environment thetaType .sfin prior reference
      encoding)
    (proposalDensity : Exact.Encoded.ChurchDensityAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) thetaType .prob proposal
      (SMCP3.constantReference thetaType reference) (Encoding.extend thetaType (inner := encoding)))
    (evidence : Exact.Encoded.WeightedPopulationAnswer (Space.product source thetaType.space)
      (FirstOrderContext.cons thetaType environment) count inner
      (Encoding.extend thetaType (inner := encoding))) :
    Encoded.ChurchMarginalInvariantAnswer source environment (pmmhModel prior inner) encoding :=
  pmmhAt (Density.Kernel.toLaw priorDensity referenceFinite.measure)
    (Density.Kernel.toLawExtended thetaType proposalDensity
      fun point => referenceFinite.measure point.1)
    (SMC.Population.Law.reencode evidence fun point =>
      ⟨(point.2, Ch.Meaning.Space.Comparison.toAtomic thetaType point.1),
        congrArg (fun value => (value, lawEncoding encoding.measurable point.2))
          (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic thetaType point.1)⟩)

end Encoded

end RePPL.Inference.SMC.Particle.PMMH
