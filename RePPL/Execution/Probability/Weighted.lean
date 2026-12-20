module

public import RePPL.Execution.Probability.Partition

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.Weighted

open RePPL.Execution.Observation Probability.Measure Probability.Real

variable {Ω X : Type} {source : Space Ω} {values : Space X}

theorem scale_sum (factor : ENNReal) (laws : Nat → Measure values) :
    Measure.smul factor (Measure.sum laws) =
      Measure.sum (fun index => Measure.smul factor (laws index)) := by
  apply Measure.ext
  intro region measurable
  rw [Measure.smul_apply_measurable _ _ measurable, Measure.sum_apply _ measurable,
    Measure.sum_apply _ measurable]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_congr
  intro index
  exact (Measure.smul_apply_measurable _ _ measurable).symm

theorem weighted_success_loss_partition (factor : ENNReal) (measure : Measure source) (x : Ω → X)
    (observed : Ω → Outcome X) (xMeasurable : MeasurableMap source values x)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed)
    (agreement : (measure.restrict (Outcome.heldEvent observed)).AE
      (fun sample => ∀ value, observed sample = .held value → value = x sample)) :
    Measure.add
        (Measure.smul factor (Outcome.successMeasure values (measure.map observed rMeasurable)))
        (Measure.sum (fun index =>
          Measure.smul factor (Partition.lostMeasure measure x observed xMeasurable index))) =
      Measure.smul factor (measure.map x xMeasurable) := by
  have partition :=
    Partition.sampler_success_loss_partition measure x observed xMeasurable rMeasurable agreement
  have scaled := congrArg (Measure.smul factor) partition
  rw [Measure.smul_add, scale_sum] at scaled
  exact scaled

theorem zero_weight_success_loss (success : Measure values) (loss : Nat → Measure values) :
    Measure.smul ENNReal.zero success = Measure.zero values ∧
      Measure.sum (fun index => Measure.smul ENNReal.zero (loss index)) = Measure.zero values := by
  constructor
  · exact Measure.zero_smul success
  · simp only [Measure.zero_smul, Measure.sum_zero]

end RePPL.Execution.Probability.Weighted
