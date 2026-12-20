module
public import RePPL.Inference.Exact.Weighting

public import RePPL.Inference.SMC.Population.Bind
public import RePPL.Inference.MCMC.Invariant.Law

@[expose] public section

set_option autoImplicit false

/-! # Rejuvenation

A probability kernel run on every lane, each lane keeping its weight, is a
population step for the kernel (`kernelStepAt`): the lane's law is the step
of the kernel's sampler at unit weight (`rejuvenate_law`), and the program is
`rejuvenateProgram`, which pairs no weight and multiplies none. Nothing about
a target enters.

A kernel that leaves a target's law invariant carries that law to itself. A
population for the target, stepped by such a kernel, is a population for the
target (`rejuvenateAt`): the step's square pasted under the population's law,
and the invariance.
-/

namespace RePPL.Inference.SMC.Population.Rejuvenate

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Safe.Rules Ch.Meaning.Safe.Values
open Forms.Population (laneProgram rejuvenateLane rejuvenateProgram)
open Exact.Weighting (valueSubstitution valueSubstitution_safe)
open Weighted.ComposeQBS (weightedSteps unitSampler_safe unit_stepBarycenter unit_bindStep
  keepWeight)
open MCMC.Invariant.Law (sectionLaw invariantAt)

variable {context : Ctx} {current next : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} (count : Nat) [NeZero count]

omit [NeZero count] in
theorem rejuvenate_safe {kernel : Code (current :: context) .prob next}
    (kernelSafe : Safe kernel Measure.Set.univ) : Safe (rejuvenateLane kernel) Measure.Set.univ :=
  Safe.bind (Safe.subst kernel valueSubstitution valueSubstitution_safe kernelSafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))

omit [NeZero count] in
/-- A rejuvenation lane's law is the step of the kernel's sampler at unit
weight: the kernel at the lane's value, each draw beside the lane's weight. -/
theorem rejuvenate_law {kernel : Code (current :: context) .prob next}
    (kernelSafe : Safe kernel Measure.Set.univ) (input : (environment context).Carrier)
    (lane : (SFinite.Lane (space current)).Carrier) :
    meaning (rejuvenateLane kernel) (rejuvenate_safe kernelSafe) (lane, input) =
      SFinite.bindStep (weightedSteps (unitSampler_safe kernelSafe) input) lane := by
  rw [unit_bindStep kernelSafe input lane]
  erw [bind_apply_everywhere _ _ _
    (Safe.subst kernel valueSubstitution valueSubstitution_safe kernelSafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))), Laws.sequence_apply]
  have reading := subst_at kernel kernelSafe valueSubstitution valueSubstitution_safe
    (Safe.subst kernel valueSubstitution valueSubstitution_safe kernelSafe)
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
  change Probability.bind (meaning (kernel.subst valueSubstitution) _ (lane, input)) _ = _
  rw [reading]
  apply congrArg (Probability.bind (meaning kernel kernelSafe (lane.1, input)))
  apply Hom.ext
  intro point
  change meaning (.ret (.pair
    (.var (.head : Var (next :: .product current (.real .nonneg) :: context) next))
    (.projectSecond (.var (.tail .head))))) _ (point, lane, input) =
    Probability.pure (SFinite.Lane (space next)) (point, lane.2)
  rw [ret_everywhere_of _ _ (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))]
  erw [pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
    projectSecond_apply _ _ (Safe.var _), var_apply, var_apply]
  rfl

/-- A probability kernel run on every lane, each lane keeping its weight, is a
population step for the kernel. -/
@[macro_inline] def kernelStepAt {kernel : Code (current :: context) .prob next}
    (kernelSafe : Safe kernel Measure.Set.univ) :
    Step.StepAnswer encode count count kernel where
  exhibit := rejuvenateProgram count kernel
  holds := by
    refine ⟨_, _, ⟨kernelSafe, rfl⟩, fun x draws => ?_,
      ⟨Bind.laneProgram_safe count (rejuvenate_safe kernelSafe), rfl⟩⟩
    have same : SFinite.stepBarycenter (weightedSteps (unitSampler_safe kernelSafe) (encode x)) =
        sectionLaw (Hom.comp (Laws.embed .prob _) (meaning kernel kernelSafe)) (encode x) :=
      unit_stepBarycenter kernelSafe (encode x)
    exact same ▸ Bind.lane_square count (rejuvenate_safe kernelSafe) (unitSampler_safe kernelSafe)
      (encode x) (rejuvenate_law kernelSafe (encode x)) draws

/-- A population for a target, with an invariant kernel for the target run on
every lane, is a population for the target. -/
@[macro_inline] def rejuvenateAt {grade : Grade} {target : Code context grade current}
    (population : Core.Law.LawAnswer
      (Law.weightedPopulationAt encode current count) target)
    (invariant : Core.Law.LawAnswer
      (invariantAt encode current) target) :
    Core.Law.LawAnswer
      (Law.weightedPopulationAt encode current count) target where
  exhibit := .bind population.exhibit (rejuvenateProgram count invariant.exhibit)
  holds := by
    obtain ⟨kernelSafe, kernelReading⟩ := invariant.realization
    have fixed := invariant.satisfaction
    rw [kernelReading, invariant.target_of population.denotation] at fixed
    apply (Move.advanceAt population population.denotation
      (stepReads := ⟨Bind.laneProgram_safe count (rejuvenate_safe kernelSafe), rfl⟩)
      (transition := fun x =>
        SFinite.stepBarycenter (weightedSteps (unitSampler_safe kernelSafe) (encode x))) ?_ ?_).holds
    · intro x
      rw [unit_stepBarycenter kernelSafe (encode x)]
      exact fixed x
    · intro x draws
      exact Bind.lane_square count (rejuvenate_safe kernelSafe) (unitSampler_safe kernelSafe)
        (encode x) (rejuvenate_law kernelSafe (encode x)) draws

end RePPL.Inference.SMC.Population.Rejuvenate
