module

public import Probability.QuasiBorel.SFinite.Weighting.Compose
public import Probability.QuasiBorel.SFinite.Probability.Sequence.Marginal

@[expose] public section

set_option autoImplicit false

open Probability.Measure hiding Space

namespace Probability.QuasiBorel.SFinite

open Probability.Real (ENNReal)

variable {source target : Space realSource}

theorem empiricalBarycenter_bind_of_marginals {count : Nat} (positive : 0 < count)
    (draws : (Population source count).Carrier)
    (sampler : Probability.Law (Population target count))
    (transition : Hom source (object target))
    (each : ∀ index, bind (ofProbability (Probability.map (laneAt target index) sampler))
      (weightedLane target) = bind (weightedLane source (draws index)) transition) :
    empiricalBarycenter count positive sampler = bind (empirical source count positive draws) transition := by
  apply Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro function measurable
  let test := measurableTest measurable
  change lintegral (empiricalBarycenter count positive sampler).val test =
    lintegral (bind (empirical source count positive draws) transition).val test
  rw [lintegral_empiricalBarycenter positive sampler test]
  rw [bind_val, Measure.lintegral_bind _ _ (weight_measurable test), empirical, lintegral_laneAverage]
  erw [lintegral_smul _ _ (ENNRealMeasurable.listSum_map _ (fun index =>
    (weight_measurable (laneTest test)).comp (laneAt target index).toMeasurable))]
  erw [lintegral_listSum_map _ _ (fun index =>
    (weight_measurable (laneTest test)).comp (laneAt target index).toMeasurable)]
  apply congrArg (ENNReal.mul _)
  apply congrArg
  apply List.map_congr_left
  intro index _
  have tested := congrArg (fun law : Law target => lintegral law.val test) (each index)
  rw [bind_val, bind_val, Measure.lintegral_bind _ _ (weight_measurable test),
    Measure.lintegral_bind _ _ (weight_measurable test), ofProbability_map, map_val,
    lintegral_map _ _ _ ((toKernel (weightedLane target)).lintegral_measurable (weight_measurable test)),
    ofProbability_val] at tested
  refine Eq.trans ?_ tested
  apply lintegral_congr
  intro population
  exact (lintegral_weightedLane test (population index)).symm

theorem bind_weightedLane_bindStep (steps : Hom source (Probability.object (Lane target)))
    (lane : (Lane source).Carrier) :
    bind (ofProbability (bindStep steps lane)) (weightedLane target) =
      bind (weightedLane source lane) (stepBarycenter steps) := by
  have proper : ProperlyWeightedLaw 1 Nat.one_pos (weightedLane source lane)
      (Probability.map (singletonPopulation source) (Probability.pure (Lane source) lane)) := by
    rw [properlyWeightedLaw_one_iff, ofProbability_pure, pure_bind]
  have composed := proper.bind steps
  rw [properlyWeightedLaw_one_iff, Probability.pure_bind] at composed
  exact composed


noncomputable def populationBindStep (count : Nat)
    (steps : Hom source (Probability.object (Lane target))) :
    Hom (Population source count) (Probability.object (Population target count)) :=
  Probability.sequence count (fun index => Hom.comp (bindStep steps) (laneAt source index))

theorem empirical_populationBindStep {count : Nat} (positive : 0 < count)
    (steps : Hom source (Probability.object (Lane target)))
    (draws : (Population source count).Carrier) :
    empiricalBarycenter count positive (populationBindStep count steps draws) =
      bind (empirical source count positive draws) (stepBarycenter steps) := by
  apply empiricalBarycenter_bind_of_marginals
  intro index
  rw [populationBindStep, Probability.sequence_project]
  exact bind_weightedLane_bindStep steps (draws index)

theorem ProperlyWeightedLaw.bindPopulation {count : Nat} {positive : 0 < count}
    {law : Law source} {sampler : Probability.Law (Population source count)}
    (proper : ProperlyWeightedLaw count positive law sampler)
    (steps : Hom source (Probability.object (Lane target))) :
    ProperlyWeightedLaw count positive (SFinite.bind law (stepBarycenter steps))
      (Probability.bind sampler (populationBindStep count steps)) := by
  rw [ProperlyWeightedLaw, empiricalBarycenter, ofProbability_bind, bind_assoc,
    ← proper, empiricalBarycenter, bind_assoc]
  apply congrArg (SFinite.bind (ofProbability sampler))
  apply Hom.ext
  exact empirical_populationBindStep positive steps

end Probability.QuasiBorel.SFinite
