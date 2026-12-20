module
meta import Trust.Claim

public import RePPL.Inference.Weighted.Compose
public meta import RePPL.Ch.Meaning.Safe.TacticAttr
public import Probability.QuasiBorel.SFinite.Weighting.Compose
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.ComposeQBS

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Safe.Values Ch.Meaning.Space.Types
open Ch.Meaning.Safe.Rules
open Ch.Meaning.Space.Monad
open RePPL.Inference.Weighted.Compose RePPL.Inference.Exact.Weighting

variable {context : Ctx} {current result : Ty}

@[safe_rule] theorem multiplyWeights_safe : Safe (multiplyWeights (context := context)
    (current := current) (result := result)) Measure.Set.univ :=
  Safe.pair (Safe.projectFirst (Safe.var _))
    (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var _))
      (Safe.projectSecond (Safe.var _)))

@[trust_claim] theorem multiplyWeights_apply
    (input : (environment (.product result (.real .nonneg) ::
      .product current (.real .nonneg) :: context)).Carrier) :
    meaning multiplyWeights multiplyWeights_safe input =
      (input.1.1, Real.NNReal.mul input.2.1.2 input.1.2) := by
  change meaning (.pair (.projectFirst (.var .head))
    (.binary (.mul rfl) (.projectSecond (.var (.tail .head)))
      (.projectSecond (.var .head)))) _ input = _
  erw [pair_apply _ _ _ (Safe.projectFirst (Safe.var _))
      (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var _))
        (Safe.projectSecond (Safe.var _))),
    projectFirst_apply _ _ (Safe.var _), binary_apply _ _ _ _
      (Safe.projectSecond (Safe.var _)) (Safe.projectSecond (Safe.var _)),
    projectSecond_apply _ _ (Safe.var _), projectSecond_apply _ _ (Safe.var _),
    var_apply, var_apply]
  rfl

theorem reweight_safe {next : Code (current :: context) .prob (.product result (.real .nonneg))}
    (nextSafe : Safe next Measure.Set.univ) : Safe (reweightCode next) Measure.Set.univ :=
  Safe.bind (Safe.subst next valueSubstitution valueSubstitution_safe nextSafe)
    (Safe.ret multiplyWeights_safe)

@[safe_rule] theorem weightedBind_safe
    {first : Code context .prob (.product current (.real .nonneg))}
    {next : Code (current :: context) .prob (.product result (.real .nonneg))}
    (firstSafe : Safe first Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ) :
    Safe (weightedBind first next) Measure.Set.univ :=
  Safe.bind firstSafe (reweight_safe nextSafe)

noncomputable def weightedSteps
    {next : Code (current :: context) .prob (.product result (.real .nonneg))}
    (nextSafe : Safe next Measure.Set.univ) (input : (environment context).Carrier) :
    Hom (space current) (Probability.object (SFinite.Lane (space result))) :=
  Hom.comp (meaning next nextSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ _ input))

@[trust_claim] theorem reweight_law
    {next : Code (current :: context) .prob (.product result (.real .nonneg))}
    (nextSafe : Safe next Measure.Set.univ) (input : (environment context).Carrier)
    (lane : (SFinite.Lane (space current)).Carrier) :
    meaning (reweightCode next) (reweight_safe nextSafe) (lane, input) =
      SFinite.bindStep (weightedSteps nextSafe input) lane := by
  erw [bind_apply_everywhere _ _ _
    (Safe.subst next valueSubstitution valueSubstitution_safe nextSafe)
    (Safe.ret multiplyWeights_safe), Laws.sequence_apply]
  have reading := subst_at next nextSafe valueSubstitution valueSubstitution_safe
    (Safe.subst next valueSubstitution valueSubstitution_safe nextSafe)
    (lane, input) (lane.1, input) (fun boundVar => by
      cases boundVar with
      | head =>
          exact (projectFirst_apply
            (.var (.head : Var (.product current (.real .nonneg) :: context)
              (.product current (.real .nonneg)))) _ (Safe.var _) (lane, input)).trans
                (congrArg Prod.fst
                  (var_apply (.head : Var (.product current (.real .nonneg) :: context)
                    (.product current (.real .nonneg))) (Safe.var _) (lane, input)))
      | tail outer => exact var_apply (.tail outer) _ _)
  change Probability.bind (meaning (next.subst valueSubstitution) _ (lane, input)) _ = _
  rw [reading]
  change Probability.bind (meaning next nextSafe (lane.1, input)) _ =
    (Hom.comp (Probability.map (SFinite.reweightLane (space result)))
      (Probability.map (Space.pairLeft SFinite.finiteWeightSpace
        (SFinite.Lane (space result)) lane.2))) (meaning next nextSafe (lane.1, input))
  rw [← Probability.map_comp]
  apply congrArg (Probability.bind (meaning next nextSafe (lane.1, input)))
  apply Hom.ext
  intro nextLane
  change meaning (.ret multiplyWeights) _ (nextLane, lane, input) =
    Probability.pure _ (nextLane.1, Real.NNReal.mul lane.2 nextLane.2)
  rw [ret_everywhere_of _ _ multiplyWeights_safe, multiplyWeights_apply]
  rfl

@[trust_claim] theorem weightedBind_law
    {first : Code context .prob (.product current (.real .nonneg))}
    {next : Code (current :: context) .prob (.product result (.real .nonneg))}
    (firstSafe : Safe first Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (weightedBind first next) (weightedBind_safe firstSafe nextSafe) input =
      Probability.bind (meaning first firstSafe input)
        (SFinite.bindStep (weightedSteps nextSafe input)) := by
  erw [bind_apply_everywhere _ _ _ firstSafe (reweight_safe nextSafe), Laws.sequence_apply]
  change Probability.bind (meaning first firstSafe input) _ = _
  apply congrArg (Probability.bind (meaning first firstSafe input))
  exact Hom.ext fun lane => reweight_law nextSafe input lane

/-- A draw paired with a density read at the draw, beside one environment. -/
noncomputable def densityPair {density : Val (result :: context) (.real .nonneg)}
    (densitySafe : Safe density Measure.Set.univ) (input : (environment context).Carrier) :
    Hom (space result) (SFinite.Lane (space result)) :=
  Space.pair (Hom.identity _)
    (Hom.comp (meaning density densitySafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ input)))

theorem densityPair_apply {density : Val (result :: context) (.real .nonneg)}
    (densitySafe : Safe density Measure.Set.univ) (input : (environment context).Carrier)
    (point : (space result).Carrier) :
    densityPair densitySafe input point = (point, meaning density densitySafe (point, input)) :=
  rfl

@[safe_rule] theorem weightedProgram_safe {proposal : Code context .prob result}
    {density : Val (result :: context) (.real .nonneg)}
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ) :
    Safe (Exact.Tools.weightedProgram proposal density) Measure.Set.univ :=
  Safe.bind proposalSafe (Safe.ret (Safe.pair (Safe.var _) densitySafe))

/-- The weighted program's law is its proposal's law, each draw paired with the
density read at it. -/
@[trust_claim] theorem weightedProgram_law {proposal : Code context .prob result}
    {density : Val (result :: context) (.real .nonneg)}
    (proposalSafe : Safe proposal Measure.Set.univ) (densitySafe : Safe density Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Exact.Tools.weightedProgram proposal density)
        (weightedProgram_safe proposalSafe densitySafe) input =
      Probability.map (densityPair densitySafe input) (meaning proposal proposalSafe input) := by
  erw [bind_apply_everywhere _ _ _ proposalSafe (Safe.ret (Safe.pair (Safe.var _) densitySafe)),
    Laws.sequence_apply]
  change Probability.bind (meaning proposal proposalSafe input) _ = _
  apply congrArg (Probability.bind (meaning proposal proposalSafe input))
  apply Hom.ext
  intro point
  change meaning (.ret (.pair (.var .head) density)) _ (point, input) =
    Probability.pure _ (point, meaning density densitySafe (point, input))
  rw [ret_everywhere_of _ _ (Safe.pair (Safe.var _) densitySafe),
    pair_apply _ _ _ (Safe.var _) densitySafe, var_apply]
  rfl

noncomputable def unitPair (output : Ty) : Hom (space output) (SFinite.Lane (space output)) :=
  Space.pair (Hom.identity _) (Hom.constant _ _ Real.NNReal.one)

/-- Turn a λCh probability sampler into a sampler of weighted pairs by
returning each draw with weight one. The result keeps the original value and
adds a finite nonnegative weight. `unitSampler_law` gives its law when the
original sampler has a safe interpretation. -/
def unitSampler (sampler : Code context .prob result) :
    Code context .prob (.product result (.real .nonneg)) :=
  Exact.Tools.weightedProgram sampler (ch% 1)

theorem unitSampler_safe {sampler : Code context .prob result}
    (samplerSafe : Safe sampler Measure.Set.univ) : Safe (unitSampler sampler) Measure.Set.univ :=
  weightedProgram_safe samplerSafe (Safe.literal _ _)

/-- The density one pairs each draw with unit weight. -/
@[trust_claim] theorem densityPair_one (input : (environment context).Carrier) :
    densityPair (Safe.literal _ _ :
        Safe (ch% 1 : Val (result :: context) (.real .nonneg)) Measure.Set.univ) input =
      unitPair result :=
  Hom.ext fun point => by
    change (point, meaning (ch% 1 : Val (result :: context) (.real .nonneg)) _ (point, input)) =
      (point, Real.NNReal.one)
    rw [literal_apply]
    exact congrArg (Prod.mk point) Real.NNReal.ofRat_one

/-- Adding unit weights maps the original sampler's probability law by
`x ↦ (x, 1)`. `samplerSafe` certifies that the source sampler has a meaning at
every environment, and `input` selects one such environment. `unitPair` is
that value-to-pair map, and `Probability.map` is the pushforward of the law.
The equality uses the general quasi-Borel semantics and requires no
first-order restriction on the result type. -/
@[trust_claim] theorem unitSampler_law {sampler : Code context .prob result}
    (samplerSafe : Safe sampler Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (unitSampler sampler) (unitSampler_safe samplerSafe) input =
      Probability.map (unitPair result) (meaning sampler samplerSafe input) := by
  rw [← densityPair_one input]
  exact weightedProgram_law samplerSafe (Safe.literal _ _) input

/-- A value paired with weight one represents its unit point mass.
`unitPair output` maps `x` to `(x, 1)`, and `SFinite.weightedLane` maps a
value-weight pair `(x, w)` to the point mass at `x` scaled by `w`.
Their composition is therefore `SFinite.unit`, the map assigning a unit point
mass to each value. This holds for every λCh output type in the quasi-Borel
semantics, with no additional premise. -/
@[trust_claim] theorem unitPair_weighted (output : Ty) :
    Hom.comp (SFinite.weightedLane (space output)) (unitPair output) =
      SFinite.unit (space output) := by
  apply Hom.ext
  intro point
  change SFinite.scale _ (Real.ENNReal.one, SFinite.pure _ point) = SFinite.pure _ point
  exact SFinite.scale_one _

noncomputable def probabilitySteps {next : Code (current :: context) .prob result}
    (nextSafe : Safe next Measure.Set.univ) (input : (environment context).Carrier) :
    Hom (space current) (Probability.object (space result)) :=
  Hom.comp (meaning next nextSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ _ input))

noncomputable def keepWeight (output : Ty) (weight : Real.NNReal) :
    Hom (space output) (SFinite.Lane (space output)) :=
  Space.pair (Hom.identity _) (Hom.constant _ _ weight)

def probabilityReturn : Val (result :: current ::
    .product current (.real .nonneg) :: context) (.product result (.real .nonneg)) :=
  ch% sample, point, draw ⊢ (draw, sample.2)

theorem probabilityReturn_safe : Safe (probabilityReturn (context := context)
    (current := current) (result := result)) Measure.Set.univ :=
  Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))

def probabilityAfter (next : Code (current :: context) .prob result) :
    Code (current :: .product current (.real .nonneg) :: context) .prob
      (.product result (.real .nonneg)) :=
  ch% sample, point ⊢ do
    let draw ← next point
    return probabilityReturn sample point draw

theorem probabilityAfter_safe {next : Code (current :: context) .prob result}
    (nextSafe : Safe next Measure.Set.univ) : Safe (probabilityAfter next) Measure.Set.univ :=
  Safe.bind (Safe.rename next _ nextSafe) (Safe.ret probabilityReturn_safe)

def probabilityContinuation (next : Code (current :: context) .prob result) :
    Code (.product current (.real .nonneg) :: context) .prob (.product result (.real .nonneg)) :=
  ch% sample ⊢ do
    let point ← pure sample.1
    probabilityAfter next sample point

theorem probabilityContinuation_safe {next : Code (current :: context) .prob result}
    (nextSafe : Safe next Measure.Set.univ) :
    Safe (probabilityContinuation next) Measure.Set.univ :=
  Safe.bind (Safe.ret (Safe.projectFirst (Safe.var _))) (probabilityAfter_safe nextSafe)

def weightedThenProbability (first : Code context .prob (.product current (.real .nonneg)))
    (next : Code (current :: context) .prob result) :
    Code context .prob (.product result (.real .nonneg)) :=
  ch% do
    let sample ← first
    probabilityContinuation next sample

theorem weightedThenProbability_safe
    {first : Code context .prob (.product current (.real .nonneg))}
    {next : Code (current :: context) .prob result}
    (firstSafe : Safe first Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ) :
    Safe (weightedThenProbability first next) Measure.Set.univ :=
  Safe.bind firstSafe (probabilityContinuation_safe nextSafe)

@[trust_claim] theorem probabilityAfter_law {next : Code (current :: context) .prob result}
    (nextSafe : Safe next Measure.Set.univ) (input : (environment context).Carrier)
    (lane : (SFinite.Lane (space current)).Carrier) :
    meaning (probabilityAfter next) (probabilityAfter_safe nextSafe) (lane.1, lane, input) =
      Probability.map (keepWeight result lane.2) (meaning next nextSafe (lane.1, input)) := by
  erw [bind_apply_everywhere _ _ _ (Safe.rename next _ nextSafe)
    (Safe.ret probabilityReturn_safe), Laws.sequence_apply]
  change Probability.bind (meaning
    (next.rename (Renaming.lift (Renaming.weaken (.product current (.real .nonneg))))) _
    (lane.1, lane, input)) _ = _
  rw [rename_at next nextSafe
    (Renaming.lift (Renaming.weaken (.product current (.real .nonneg)))) _
    (target := current :: .product current (.real .nonneg) :: context)
    (lane.1, lane, input) (lane.1, input)
    (Ch.Meaning.Space.Renaming.renamed_agreement
      (Renaming.weaken (.product current (.real .nonneg))) (lane, input) input
      (fun _ => rfl) lane.1)]
  apply congrArg (Probability.bind (meaning next nextSafe (lane.1, input)))
  apply Hom.ext
  intro point
  change meaning (.ret (probabilityReturn (context := context) (current := current)
    (result := result))) _ (point, lane.1, lane, input) =
    Probability.pure (SFinite.Lane (space result)) (point, lane.2)
  rw [ret_everywhere_of _ _ probabilityReturn_safe]
  change Probability.pure _ (meaning (.pair
    (.var (.head : Var (result :: current :: .product current (.real .nonneg) :: context) result))
    (.projectSecond (.var (.tail (.tail .head))))) _ (point, lane.1, lane, input)) = _
  erw [pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
    projectSecond_apply _ _ (Safe.var _), var_apply, var_apply]
  rfl

@[trust_claim] theorem probabilityContinuation_law
    {next : Code (current :: context) .prob result} (nextSafe : Safe next Measure.Set.univ)
    (input : (environment context).Carrier) (lane : (SFinite.Lane (space current)).Carrier) :
    meaning (probabilityContinuation next) (probabilityContinuation_safe nextSafe) (lane, input) =
      Probability.map (keepWeight result lane.2) (meaning next nextSafe (lane.1, input)) := by
  erw [bind_apply_everywhere _ _ _ (Safe.ret (Safe.projectFirst (Safe.var _)))
    (probabilityAfter_safe nextSafe), Laws.sequence_apply]
  change Probability.bind (meaning (.ret (.projectFirst
    (.var (.head : Var (.product current (.real .nonneg) :: context)
      (.product current (.real .nonneg)))))) _ (lane, input)) _ = _
  rw [ret_everywhere_of _ _ (Safe.projectFirst (Safe.var _)),
    projectFirst_apply _ _ (Safe.var _), var_apply]
  change Probability.bind (Probability.pure _ lane.1) _ = _
  rw [Probability.pure_bind]
  exact probabilityAfter_law nextSafe input lane

@[trust_claim] theorem unit_bindStep {next : Code (current :: context) .prob result}
    (nextSafe : Safe next Measure.Set.univ) (input : (environment context).Carrier)
    (lane : (SFinite.Lane (space current)).Carrier) :
    SFinite.bindStep (weightedSteps (unitSampler_safe nextSafe) input) lane =
      Probability.map (keepWeight result lane.2) (meaning next nextSafe (lane.1, input)) := by
  change Probability.map _ (Probability.map _
    (meaning (unitSampler next) (unitSampler_safe nextSafe) (lane.1, input))) = _
  rw [unitSampler_law nextSafe (lane.1, input)]
  change (Hom.comp (Probability.map (SFinite.reweightLane (space result)))
    (Hom.comp (Probability.map (Space.pairLeft SFinite.finiteWeightSpace
      (SFinite.Lane (space result)) lane.2)) (Probability.map (unitPair result))))
        (meaning next nextSafe (lane.1, input)) = _
  rw [← Probability.map_comp, ← Probability.map_comp]
  apply congrArg (fun mapping => Probability.map mapping (meaning next nextSafe (lane.1, input)))
  apply Hom.ext
  intro point
  change (point, Real.NNReal.mul lane.2 Real.NNReal.one) = (point, lane.2)
  rw [Real.NNReal.mul_one]

@[trust_claim] theorem weightedThenProbability_eq
    {first : Code context .prob (.product current (.real .nonneg))}
    {next : Code (current :: context) .prob result}
    (firstSafe : Safe first Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ) :
    meaning (weightedThenProbability first next) (weightedThenProbability_safe firstSafe nextSafe) =
      meaning (weightedBind first (unitSampler next))
        (weightedBind_safe firstSafe (unitSampler_safe nextSafe)) := by
  apply Hom.ext
  intro input
  erw [bind_apply_everywhere _ _ _ firstSafe (probabilityContinuation_safe nextSafe),
    Laws.sequence_apply, weightedBind_law firstSafe (unitSampler_safe nextSafe) input]
  change Probability.bind (meaning first firstSafe input) _ = _
  apply congrArg (Probability.bind (meaning first firstSafe input))
  exact Hom.ext fun lane => (probabilityContinuation_law nextSafe input lane).trans
    (unit_bindStep nextSafe input lane).symm

@[trust_claim] theorem unit_stepBarycenter {next : Code (current :: context) .prob result}
    (nextSafe : Safe next Measure.Set.univ) (input : (environment context).Carrier) :
    SFinite.stepBarycenter (weightedSteps (unitSampler_safe nextSafe) input) =
      Hom.comp (SFinite.ofProbabilityHom (space result)) (probabilitySteps nextSafe input) := by
  apply Hom.ext
  intro point
  change SFinite.bind (SFinite.ofProbability
    (meaning (unitSampler next) (unitSampler_safe nextSafe) (point, input)))
      (SFinite.weightedLane (space result)) = _
  rw [unitSampler_law nextSafe (point, input), SFinite.ofProbability_map, SFinite.bind_map,
    unitPair_weighted, SFinite.bind_unit]
  rfl

@[trust_claim] theorem weightedThenProbability_proper
    {first : Code context .prob (.product current (.real .nonneg))}
    {next : Code (current :: context) .prob result}
    (firstSafe : Safe first Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ)
    (input : (environment context).Carrier) {target : SFinite.Law (space current)}
    (proper : SFinite.ProperlyWeightedLaw 1 Nat.one_pos target
      (Probability.map (SFinite.singletonPopulation (space current))
        (meaning first firstSafe input))) :
    SFinite.ProperlyWeightedLaw 1 Nat.one_pos
      (SFinite.bind target (Hom.comp (SFinite.ofProbabilityHom (space result))
        (probabilitySteps nextSafe input)))
      (Probability.map (SFinite.singletonPopulation (space result))
        (meaning (weightedThenProbability first next)
          (weightedThenProbability_safe firstSafe nextSafe) input)) := by
  have extended := proper.bind (weightedSteps (unitSampler_safe nextSafe) input)
  rw [unit_stepBarycenter nextSafe input,
    ← weightedBind_law firstSafe (unitSampler_safe nextSafe) input,
    ← weightedThenProbability_eq firstSafe nextSafe] at extended
  exact extended

end RePPL.Inference.Weighted.ComposeQBS

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
