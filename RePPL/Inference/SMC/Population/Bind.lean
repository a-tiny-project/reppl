module
public import RePPL.Inference.SMC.Forms.Population

public import RePPL.Inference.SMC.Population.Step
public import RePPL.Inference.Weighted.Law
public import RePPL.Ch.Meaning.Space.Tensor.Marginal
public import Probability.QuasiBorel.SFinite.Weighting.Bind

@[expose] public section

set_option autoImplicit false

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Bind

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population (populationTy laneProgram)

variable {context : Ctx} {current next : Ty} (count : Nat)
  {lane : Code (.product current (.real .nonneg) :: context) .prob (.product next (.real .nonneg))}
  (laneSafe : Safe lane Measure.Set.univ)

include laneSafe in
theorem laneProgram_safe : Safe (laneProgram count lane) Measure.Set.univ :=
  Safe.vmap (Safe.var _)
    (Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.rename lane (Renaming.lift (Renaming.weaken (populationTy count current))) laneSafe))

theorem laneProgram_marginal (input : (environment context).Carrier)
    (draws : (space (populationTy count current)).Carrier) (index : Fin count) :
    Probability.map (Hom.comp (SFinite.laneAt (space next) index) (Law.lanes count next))
      (meaning (laneProgram count lane) (laneProgram_safe count laneSafe) (draws, input)) =
      meaning lane laneSafe (draws (index, ()), input) := by
  let renamedSafe := Safe.rename lane
    (Renaming.lift (Renaming.weaken (populationTy count current))) laneSafe
  unfold laneProgram
  erw [Safe.Values.vmap_apply _ _ _ (Safe.var _) renamedSafe]
  change Probability.map _ (Probability.map _ _) = _
  rw [← Hom.comp_apply, ← Probability.map_comp]
  change Probability.map (Space.project (fun _ : Shape.Index [count] =>
    space (.product next (.real .nonneg))) (index, ())) _ = _
  rw [Space.Tensor.Laws.product_project]
  change meaning (lane.rename _) renamedSafe
    ((meaning (.var (.head : Var (populationTy count current :: context)
      (populationTy count current))) (Safe.var _) (draws, input)) (index, ()), draws, input) = _
  rw [Safe.Values.var_apply]
  exact rename_at lane laneSafe _ renamedSafe _ _ (fun boundVar => by
    cases boundVar <;> rfl)

open Ch.Meaning.Square
open Weighted.Compose (reweightCode)
open Weighted.ComposeQBS (reweight_safe reweight_law weightedSteps)
open MCMC.Invariant.Law (sectionLaw)

variable [NeZero count]

/-- A lane whose law at each weighted value is a weighted sampler's step from
it, run on every lane, is the sampler's barycenter on the population's law. -/
theorem lane_square
    {sampler : Code (current :: context) .prob (.product next (.real .nonneg))}
    (samplerSafe : Safe sampler Measure.Set.univ) (input : (environment context).Carrier)
    (law : ∀ entry, meaning lane laneSafe (entry, input) =
      SFinite.bindStep (weightedSteps samplerSafe input) entry)
    (draws : (space (populationTy count current)).Carrier) :
    Commutes (Law.laneEmpirical count current) (SFinite.stepBarycenter (weightedSteps samplerSafe input))
      (sectionLaw (Hom.comp (Laws.embed .prob _)
        (meaning (laneProgram count lane) (laneProgram_safe count laneSafe))) input)
      (Law.laneEmpirical count next) draws := by
  unfold Commutes
  change SFinite.bind (SFinite.empirical _ count _ (Law.lanes count current draws)) _ =
    SFinite.bind (SFinite.ofProbability _) (Hom.comp (SFinite.empirical _ count _) (Law.lanes count next))
  rw [← SFinite.bind_map, ← SFinite.ofProbability_map]
  symm
  apply SFinite.empiricalBarycenter_bind_of_marginals
  intro index
  rw [← Hom.comp_apply, ← Probability.map_comp]
  erw [laneProgram_marginal count laneSafe, law]
  exact SFinite.bind_weightedLane_bindStep _ _

theorem weighted_square
    {sampler : Code (current :: context) .prob (.product next (.real .nonneg))}
    (samplerSafe : Safe sampler Measure.Set.univ) (input : (environment context).Carrier)
    (draws : (space (populationTy count current)).Carrier) :
    Commutes (Law.laneEmpirical count current) (SFinite.stepBarycenter (weightedSteps samplerSafe input))
      (sectionLaw (Hom.comp (Laws.embed .prob _)
        (meaning (laneProgram count (reweightCode sampler))
          (laneProgram_safe count (reweight_safe samplerSafe)))) input)
      (Law.laneEmpirical count next) draws :=
  lane_square count (reweight_safe samplerSafe) samplerSafe input
    (reweight_law samplerSafe input) draws

/-- A weighted sampler of a kernel program, run on every lane with its weight
multiplied into the lane's, is a population step for the kernel. -/
@[macro_inline] def stepAt {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {right : Grade} {body : Code (current :: context) right next}
    (continuation : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode) next) body) :
    Step.StepAnswer encode count count body where
  exhibit := laneProgram count (reweightCode continuation.exhibit)
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := continuation.holds
    refine ⟨_, _, ⟨bodySafe, rfl⟩, fun x draws => ?_,
      ⟨laneProgram_safe count (reweight_safe samplerSafe), rfl⟩⟩
    have same : SFinite.stepBarycenter (weightedSteps samplerSafe (encode x)) =
        sectionLaw (Hom.comp (Laws.embed right _) (meaning body bodySafe)) (encode x) :=
      Hom.ext fun arrived => satisfied (arrived, x)
    exact same ▸ weighted_square count samplerSafe (encode x) draws

/-- A population for a source and a weighted sampler of a continuation answer
their bind: the population, then the continuation's step. -/
@[macro_inline] def bindAt {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    {left right : Grade} {source : Code context left current} {body : Code (current :: context) right next}
    (population : Core.Law.LawAnswer
      (Law.weightedPopulationAt encode current count) source)
    (continuation : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode) next) body) :
    Core.Law.LawAnswer
      (Law.weightedPopulationAt encode next count) (.bind source body) :=
  Step.advance population (stepAt count continuation)

end RePPL.Inference.SMC.Population.Bind
