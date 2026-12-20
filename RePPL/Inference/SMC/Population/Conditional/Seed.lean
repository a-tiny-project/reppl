module

public import RePPL.Inference.SMC.Population.Conditional.Empty
public import RePPL.Inference.Weighted.ExactBridge

@[expose] public section

set_option autoImplicit false

/-!
# Seeding a conditional population

A conditional population is a statement about laws: of its target, of its
forward program and of its own program. So it transports along law equality
of the target and of the forward program (`ConditionalAnswer.congr`).

The forward program a conditional population built by the rules names begins
with the unit population (`Empty.emptyAt`) and runs a lane program on it. The
forward program sequential Monte Carlo starts from replicates a weighted
sampler (`Forms.Population.replicateProgram`). They have one law when the lane
program reads the sampler beneath the unit lane: every lane of the replicate
draws the sampler, and every lane of the unit population draws the sampler
reweighted by the lane's unit weight (`replicate_meaning`).

Importance sampling seeds a conditional population this way (`seedAt`): the
unit population, extended by a proposal weighed by a density, is a
conditional population for the target the density reweights the proposal to,
and its forward program has the law of the replicated importance sampler
(`importanceProgram`, whose law is the proposal paired with its density,
`importance_meaning`).
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Conditional

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population (populationTy laneProgram replicateProgram)
open MCMC.Invariant.Law (sectionLaw)

variable {context : Ctx} {current : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {count : Nat} [NeZero count]

/-- A conditional population transports along law equality of its target and
of its forward program, at the environments the encoding reaches. -/
@[macro_inline] def ConditionalAnswer.congr {grade other : Grade}
    {target : Code context grade current} {target' : Code context other current}
    {forward forward' : Code context .prob (populationTy count current)}
    (held : ConditionalAnswer encode count forward target)
    (targetSafe : Safe target' Measure.Set.univ) (forwardSafe : Safe forward' Measure.Set.univ)
    (sameTarget : ∀ (heldSafe : Safe target Measure.Set.univ) x,
      Laws.embed other (space current) (meaning target' targetSafe (encode x)) =
        Laws.embed grade (space current) (meaning target heldSafe (encode x)))
    (sameForward : ∀ (heldSafe : Safe forward Measure.Set.univ) x,
      meaning forward' forwardSafe (encode x) = meaning forward heldSafe (encode x)) :
    ConditionalAnswer encode count forward' target' where
  exhibit := held.exhibit
  holds := by
    obtain ⟨_, _, ⟨heldTargetSafe, rfl⟩, ⟨heldForwardSafe, law⟩, ⟨conditionalSafe, rfl⟩⟩ :=
      held.holds
    refine ⟨_, _, ⟨targetSafe, rfl⟩, ⟨forwardSafe, fun x => ?_⟩, ⟨conditionalSafe, rfl⟩⟩
    show SFinite.ConditionalLaw _ _ (Laws.embed .prob _ (meaning forward' forwardSafe (encode x)))
      (Laws.embed other (space current) (meaning target' targetSafe (encode x))) _
    rw [sameTarget heldTargetSafe x, sameForward heldForwardSafe x]
    exact law x

namespace Seed

open Ch.Meaning.Safe.Values Ch.Meaning.Safe.Rules
open Weighted.Compose (reweightCode)
open Weighted.ComposeQBS (reweight_safe reweight_law weightedSteps densityPair densityPair_apply
  weightedProgram_safe weightedProgram_law)
open Conditional.Empty (unitLanes unitLanes_safe unitLanes_apply emptyAt)
open MCMC.Invariant.Bind (ret_law)

variable (count) {result : Ty}

omit [NeZero count] in
theorem replicate_safe {sampler : Code context .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Measure.Set.univ) :
    Safe (replicateProgram count sampler) Measure.Set.univ :=
  Safe.vmap (Safe.tabulate (Safe.var _))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename sampler _ samplerSafe))

/-- The unit population followed by a lane program beneath the unit lane. -/
def unitProgram (lane : Code (.unit :: context) .prob (.product result (.real .nonneg))) :
    Code context .prob (populationTy count result) :=
  ch% do
    let units ← pure (unitLanes count)
    laneProgram count (reweightCode lane)

omit [NeZero count] in
theorem unit_safe {lane : Code (.unit :: context) .prob (.product result (.real .nonneg))}
    (laneSafe : Safe lane Measure.Set.univ) :
    Safe (unitProgram count lane) Measure.Set.univ :=
  Safe.bind (Safe.ret (unitLanes_safe count)) (Bind.laneProgram_safe count (reweight_safe laneSafe))

omit [NeZero count] in
/-- A lane program with a sampler's law beneath the unit lane, reweighted from
a lane of unit weight, has the sampler's law. -/
theorem unit_lane {sampler : Code context .prob (.product result (.real .nonneg))}
    {lane : Code (.unit :: context) .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Measure.Set.univ) (laneSafe : Safe lane Measure.Set.univ)
    (input : (environment context).Carrier)
    (same : meaning lane laneSafe (((), input) : (environment (.unit :: context)).Carrier) =
      meaning sampler samplerSafe input)
    (unitLane : (SFinite.Lane (space .unit)).Carrier) (unit : unitLane.2 = Real.NNReal.one) :
    meaning sampler samplerSafe input =
      SFinite.bindStep (weightedSteps laneSafe input) unitLane := by
  obtain ⟨point, weight⟩ := unitLane
  subst unit
  change _ = (Hom.comp (Probability.map (SFinite.reweightLane (space result)))
      (Probability.map (Space.pairLeft SFinite.finiteWeightSpace
        (SFinite.Lane (space result)) Real.NNReal.one)))
    (meaning lane laneSafe (((), input) : (environment (.unit :: context)).Carrier))
  rw [same]
  have identity : Hom.comp (SFinite.reweightLane (space result))
      (Space.pairLeft SFinite.finiteWeightSpace (SFinite.Lane (space result)) Real.NNReal.one) =
      Hom.identity _ :=
    Hom.ext fun lane => Prod.ext rfl (Real.NNReal.one_mul lane.2)
  rw [← Probability.map_comp, identity, Probability.map_id]
  rfl

omit [NeZero count] in
/-- Replicating a weighted sampler has the law of running, on every lane of the
unit population, a lane program with the sampler's law beneath the unit
lane. -/
theorem replicate_meaning {sampler : Code context .prob (.product result (.real .nonneg))}
    {lane : Code (.unit :: context) .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Measure.Set.univ) (laneSafe : Safe lane Measure.Set.univ)
    (same : ∀ input, meaning lane laneSafe (((), input) : (environment (.unit :: context)).Carrier) =
      meaning sampler samplerSafe input)
    (input : (environment context).Carrier) :
    meaning (replicateProgram count sampler) (replicate_safe count samplerSafe) input =
      meaning (unitProgram count lane) (unit_safe count laneSafe) input := by
  let renamedSafe := Safe.rename sampler (Renaming.weaken (.index [count])) samplerSafe
  let reweightSafe := reweight_safe laneSafe
  let liftedSafe := Safe.rename _ (Renaming.lift (Renaming.weaken (populationTy count .unit)))
    reweightSafe
  unfold unitProgram
  erw [bind_apply_everywhere _ _ _ (Safe.ret (unitLanes_safe count))
      (Bind.laneProgram_safe count reweightSafe), Laws.sequence_apply,
    Safe.Rules.ret_everywhere_of _ _ (unitLanes_safe count)]
  change _ = Probability.bind (Probability.pure _ _) _
  rw [Probability.pure_bind]
  unfold replicateProgram Exact.Forms.MonteCarlo.monteCarloDraws laneProgram
  erw [Safe.Values.vmap_apply _ _ _ (Safe.tabulate (Safe.var _)) renamedSafe,
    Safe.Values.vmap_apply _ _ _ (Safe.var _) liftedSafe]
  refine congrArg (Space.Tensor.Laws.map .prob _).toFun
    (Space.Tensor.Laws.product_congr_at .prob [count] _ _ fun index => ?_)
  change meaning (sampler.rename _) renamedSafe (_, input) =
    meaning (Phrase.rename (reweightCode lane) _) liftedSafe (_, _, input)
  rw [rename_at sampler samplerSafe _ renamedSafe _ input (fun _ => rfl)]
  erw [rename_at _ reweightSafe _ liftedSafe _ (_, input)
      (fun boundVar => by cases boundVar <;> rfl),
    reweight_law _ input]
  refine unit_lane samplerSafe laneSafe input (same input) _ ?_
  change ((meaning (Phrase.var .head : Val (populationTy count .unit :: context) _) (Safe.var _)
    (meaning (unitLanes (context := context) count) (unitLanes_safe count) input, input)) index).2 = _
  rw [Safe.Values.var_apply]
  exact congrArg Prod.snd (unitLanes_apply count input index)

/-- The importance sampler: draw from the proposal and pair the draw with the
density there. -/
def importanceProgram (proposal : Code context .prob result)
    (density : Val (result :: context) (.real .nonneg)) :
    Code context .prob (.product result (.real .nonneg)) :=
  ch% do
    let value ← proposal
    let weight ← pure density
    return (value, weight)

omit [NeZero count] in
theorem importance_safe {proposal : Code context .prob result}
    {density : Val (result :: context) (.real .nonneg)}
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ) :
    Safe (importanceProgram proposal density) Measure.Set.univ :=
  Safe.bind proposalSafe (Safe.bind (Safe.ret densitySafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))

omit [NeZero count] in
/-- The importance sampler's law is the proposal paired with its density. -/
theorem importance_meaning {proposal : Code context .prob result}
    {density : Val (result :: context) (.real .nonneg)}
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (importanceProgram proposal density) (importance_safe proposalSafe densitySafe) input =
      meaning (Exact.Tools.weightedProgram proposal density)
        (weightedProgram_safe proposalSafe densitySafe) input := by
  have inner : meaning (.bind (.ret density) (.ret (.pair (.var (.tail .head)) (.var .head))) :
        Code (result :: context) .prob (.product result (.real .nonneg)))
        (Safe.bind (Safe.ret densitySafe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) =
      meaning (.ret (.pair (.var .head) density) :
        Code (result :: context) .prob (.product result (.real .nonneg)))
        (Safe.ret (Safe.pair (Safe.var _) densitySafe)) := by
    apply Hom.ext
    intro point
    erw [bind_apply_everywhere _ _ _ (Safe.ret densitySafe)
        (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))), Laws.sequence_apply,
      Safe.Rules.ret_everywhere_of _ _ densitySafe]
    change Probability.bind (Probability.pure _ _) _ = _
    rw [Probability.pure_bind]
    erw [Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.var _) (Safe.var _)),
      Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.var _) densitySafe),
      pair_apply _ _ _ (Safe.var _) (Safe.var _), pair_apply _ _ _ (Safe.var _) densitySafe,
      var_apply, var_apply, var_apply]
    rfl
  erw [bind_apply_everywhere _ _ _ proposalSafe
      (Safe.bind (Safe.ret densitySafe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))),
    bind_apply_everywhere _ _ _ proposalSafe (Safe.ret (Safe.pair (Safe.var _) densitySafe)), inner]
  rfl

variable {count}

/-- Importance sampling seeds a conditional population. When the proposal
reweighted by the density has the target's law at every reached environment,
the unit population extended by the proposal is a conditional population for
the target, paired with the replicated importance sampler. -/
@[macro_inline] def seedAt {grade : Grade} {target : Code context grade result}
    (targetSafe : Safe target Measure.Set.univ) (proposal : Code context .prob result)
    (density : Val (result :: context) (.real .nonneg))
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (reweights : ∀ x,
      SFinite.bind (Laws.embed .prob (space result) (meaning proposal proposalSafe (encode x)))
          (Hom.comp (SFinite.weightedLane (space result)) (densityPair densitySafe (encode x))) =
        Laws.embed grade (space result) (meaning target targetSafe (encode x))) :
    ConditionalAnswer encode count (replicateProgram count (importanceProgram proposal density))
      target :=
  let renamedProposal := Safe.rename proposal (Renaming.weaken .unit) proposalSafe
  let renamedDensity := Safe.rename density (Renaming.lift (Renaming.weaken .unit)) densitySafe
  let renamedTarget := Safe.rename target (Renaming.weaken .unit) targetSafe
  have proposalAt : ∀ input, meaning (proposal.rename (Renaming.weaken .unit)) renamedProposal
      (((), input) : (environment (.unit :: context)).Carrier) =
      meaning proposal proposalSafe input := fun input =>
    rename_at proposal proposalSafe _ renamedProposal _ _ (fun _ => rfl)
  have targetAt : ∀ input, meaning (target.rename (Renaming.weaken .unit)) renamedTarget
      (((), input) : (environment (.unit :: context)).Carrier) =
      meaning target targetSafe input := fun input =>
    rename_at target targetSafe _ renamedTarget _ _ (fun _ => rfl)
  have densityAt : ∀ input, densityPair renamedDensity
      (((), input) : (environment (.unit :: context)).Carrier) = densityPair densitySafe input :=
    fun input => Hom.ext fun point => Prod.ext rfl
      (rename_at density densitySafe _ renamedDensity _ _
        (fun boundVar => by cases boundVar <;> rfl))
  ConditionalAnswer.congr
    (proposeAt (emptyAt count) renamedTarget (proposal.rename (Renaming.weaken .unit))
      (density.rename (Renaming.lift (Renaming.weaken .unit))) renamedProposal renamedDensity
      (fun x => by
        show SFinite.bind (Laws.embed .prob (space result)
            (meaning (proposal.rename (Renaming.weaken .unit)) renamedProposal ((), encode x.2)))
            (Hom.comp (SFinite.weightedLane (space result)) (densityPair renamedDensity
              ((), encode x.2))) =
          Laws.embed grade (space result)
            (meaning (target.rename (Renaming.weaken .unit)) renamedTarget ((), encode x.2))
        rw [proposalAt, targetAt, densityAt]
        exact reweights x.2)
      (parent := .unit) Safe.unit
      (fun _ _ _ _ _ agree => SFinite.bind_congr rfl fun arrival => agree arrival rfl))
    targetSafe (replicate_safe count (importance_safe proposalSafe densitySafe))
    (fun heldSafe x => by
      refine Eq.symm ((bind_embed_everywhere _ _ heldSafe (Safe.ret Safe.unit) renamedTarget
        (encode x)).trans ?_)
      rw [ret_law Safe.unit, SFinite.pure_bind]
      exact congrArg (Laws.embed grade (space result)) (targetAt (encode x)))
    (fun heldSafe x =>
      (replicate_meaning count (importance_safe proposalSafe densitySafe)
        (weightedProgram_safe renamedProposal renamedDensity)
        (fun input => by
          rw [weightedProgram_law renamedProposal renamedDensity, importance_meaning proposalSafe densitySafe,
            weightedProgram_law proposalSafe densitySafe, proposalAt, densityAt])
        (encode x)))

end Seed

end RePPL.Inference.SMC.Population.Conditional
