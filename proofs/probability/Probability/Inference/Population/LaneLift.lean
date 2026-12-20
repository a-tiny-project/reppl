module

public import Probability.Inference.Population
open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace Probability.Inference

open Probability.Real Probability.Measure

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

public section

@[expose] def WeightedPreserves {space : Space α} {result : Space β}
    (source : Measure space) (target : Measure result)
    (move : Kernel (Space.product space nonnegativeBorel) (Space.product result nonnegativeBorel)) : Prop :=
  ∀ weighted, ProperlyWeighted source weighted → ProperlyWeighted target (weighted.bind move)

theorem WeightedPreserves.comp {middle : Space β} {space : Space α} {result : Space γ}
    {source : Measure space} {between : Measure middle} {target : Measure result}
    {first : Kernel (Space.product space nonnegativeBorel) (Space.product middle nonnegativeBorel)}
    {second : Kernel (Space.product middle nonnegativeBorel) (Space.product result nonnegativeBorel)}
    (firstKeeps : WeightedPreserves source between first)
    (secondKeeps : WeightedPreserves between target second) :
    WeightedPreserves source target (first.comp second) := by
  intro weighted properlyWeighted
  rw [← Measure.bind_assoc]
  exact secondKeeps _ (firstKeeps _ properlyWeighted)

theorem pick_intertwines_of_lanes {ι : Type} {lanes : Lanes ι} {space : Space α}
    {result : Space β} {step : Kernel (populationSpace ι space) (populationSpace ι result)}
    {lane : Kernel (Space.product space nonnegativeBorel) (Space.product result nonnegativeBorel)}
    (marginals : LaneMarginals step lane) :
    Over (pick lanes space) (pick lanes result) step lane := by
  apply Kernel.ext
  intro draws
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  have lanesMeasurable : ∀ index, ENNRealMeasurable (populationSpace ι result)
      (fun next => function (next index)) :=
    fun index => measurable.comp (lane_measurable result index)
  rw [Kernel.lintegral_comp _ _ _ measurable, Kernel.lintegral_comp _ _ _ measurable,
    lintegral_pick _ _ (Kernel.lintegral_measurable _ measurable),
    lintegral_congr _ fun next => lintegral_pick lanes next measurable,
    lintegral_smul _ _ (ENNRealMeasurable.listSum_map lanes.list lanesMeasurable),
    lintegral_listSum_map _ lanes.list lanesMeasurable]
  refine congrArg (ENNReal.mul _)
    (congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun index _ => ?_))
  rw [← lintegral_map _ _ (lane_measurable result index) measurable, marginals draws index]

theorem step_invariant_of_pick_intertwines {ι κ : Type} {inLanes : Lanes ι} {outLanes : Lanes κ}
    {space : Space α} {result : Space β} {source : Measure space} {target : Measure result}
    {step : Kernel (populationSpace ι space) (populationSpace κ result)}
    {move : Kernel (Space.product space nonnegativeBorel) (Space.product result nonnegativeBorel)}
    (keeps : WeightedPreserves source target move)
    (square : Over (pick inLanes space) (pick outLanes result) step move) :
    StepInvariant inLanes outLanes source target step := by
  intro population invariant
  refine empirical_invariant_iff_properlyWeighted.mpr ?_
  rw [Over.carries square population]
  exact keeps _ (pick_properlyWeighted invariant)

end

end Probability.Inference
