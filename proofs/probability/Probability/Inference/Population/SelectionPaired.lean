module

public import Probability.Inference.Population.SelectionDensity
public import Probability.Inference.SPI
import Probability.Measure.Integral.Lebesgue.AlmostEverywhere

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace Probability.Inference

open Probability.Real Probability.Measure

public section

variable {α : Type} {space : Space α}

theorem lintegral_selection_marked {ι : Type} (lanes : Lanes ι)
    (population : Measure (populationSpace ι space))
    (fallback : Kernel (populationSpace ι space) (Space.discrete ι))
    (positive : population.AE fun draws => totalWeight lanes draws ≠ NNReal.zero)
    {function : ((ι → α × NNReal) × ι) → ENNReal}
    (measurable : ENNRealMeasurable (markedSpace ι space) function) :
    lintegral population (fun draws => lintegral (laneLaw lanes space fallback draws)
      (fun lane => function (draws, lane))) =
      lintegral (extended lanes population) (fun marked =>
        ENNReal.mul (inverseMeanWeight lanes marked) (function marked)) := by
  rw [extended, Measure.lintegral_bind _ _
    (ENNRealMeasurable.mul (inverseMeanWeight_measurable lanes space) measurable)]
  refine lintegral_congr_ae (positive.mono fun draws nonzero => ?_)
  change lintegral (laneLaw lanes space fallback draws) (fun lane => function (draws, lane)) =
    lintegral (markedLane lanes space draws) (fun marked =>
      ENNReal.mul (inverseMeanWeight lanes marked) (function marked))
  rw [laneLaw_positive lanes space fallback draws nonzero,
    lintegral_markedLane lanes draws
      (ENNRealMeasurable.mul (inverseMeanWeight_measurable lanes space) measurable)]
  exact lintegral_categorical_marked lanes draws fun lane => function (draws, lane)

theorem selected_paired {ι : Type} {lanes : Lanes ι}
    {population : Measure (populationSpace ι space)} {target base : Measure space}
    {conditional : Kernel space (markedSpace ι space)}
    (law : ConditionalLaw lanes population target conditional)
    (markov : ∀ point, Measure.IsProbability (conditional point))
    (finite : Kernel.IsSFinite conditional)
    (fallback : Kernel (populationSpace ι space) (Space.discrete ι))
    (fallbackMarkov : ∀ draws, Measure.IsProbability (fallback draws))
    {density : α → NNReal} (measurable : MeasurableMap space nonnegativeBorel density)
    (isDensity : Measure.IsDensity target base fun point => ENNReal.finite (density point))
    (positive : population.AE fun draws => totalWeight lanes draws ≠ NNReal.zero) :
    Paired base
      ((population.bind (selection lanes space fallback fallbackMarkov)).map Prod.fst
        (draw_value_measurable space))
      (selectedDensity lanes conditional fun point => ENNReal.finite (density point))
      (readEstimate conditional finite
        (fun pair => NNReal.mul (density pair.1)
          (NNReal.div NNReal.one (meanWeight lanes pair.2.1)))
        (selectedEstimate_measurable lanes space measurable))
      (Kernel.IsSFinite.ofMarkov
        (selected_density_unbiased law markov finite measurable isDensity).2.probability)
      ((population.bind (selection lanes space fallback fallbackMarkov)).map
        (fun draw => (draw.1, NNReal.mul (density draw.1) (NNReal.div NNReal.one draw.2)))
        (Space.pair_measurable (Space.first_measurable _ _)
          (weight_mul_measurable (measurable.comp (Space.first_measurable _ _))
            (weight_inverse_measurable (Space.second_measurable _ _))))) := by
  obtain ⟨selectedDensityLaw, unbiased⟩ := selected_density_unbiased law markov finite measurable isDensity
  refine ⟨?_, unbiased, ?_⟩
  · rw [selected_eq_positive lanes fallback fallbackMarkov positive]
    exact selectedDensityLaw
  · refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
    let value : α × ((ι → α × NNReal) × ι) → NNReal := fun pair =>
      NNReal.mul (density pair.1) (NNReal.div NNReal.one (meanWeight lanes pair.2.1))
    have valueMeasurable : MeasurableMap (Space.product space (markedSpace ι space))
        nonnegativeBorel value := selectedEstimate_measurable lanes space measurable
    have jointMeasurable : MeasurableMap (Space.product space (markedSpace ι space))
        (Space.product space nonnegativeBorel) (fun pair => (pair.1, value pair)) :=
      Space.pair_measurable (Space.first_measurable _ _) valueMeasurable
    have readMeasurable := functionMeasurable.comp
      (jointMeasurable.comp (readMarked_measurable lanes space))
    have inverseMeasurable := inverseMeanWeight_measurable lanes space
    rw [lintegral_map _ _ _ functionMeasurable, Measure.lintegral_bind _ _
      (functionMeasurable.comp (Space.pair_measurable (Space.first_measurable _ _)
        (weight_mul_measurable (measurable.comp (Space.first_measurable _ _))
          (weight_inverse_measurable (Space.second_measurable _ _)))))]
    have selectedIntegral : lintegral population (fun draws =>
        lintegral (selection lanes space fallback fallbackMarkov draws)
          (fun draw => function (draw.1, NNReal.mul (density draw.1)
            (NNReal.div NNReal.one draw.2)))) =
        lintegral (extended lanes population) (fun marked =>
          ENNReal.mul (inverseMeanWeight lanes marked)
            (function (reference marked, value (reference marked, marked)))) := by
      refine Eq.trans (lintegral_congr _ fun draws => ?_)
        (lintegral_selection_marked lanes population fallback positive readMeasurable)
      exact lintegral_selection lanes space fallback fallbackMarkov draws
        (functionMeasurable.comp (Space.pair_measurable (Space.first_measurable _ _)
          (weight_mul_measurable (measurable.comp (Space.first_measurable _ _))
            (weight_inverse_measurable (Space.second_measurable _ _)))))
    rw [selectedIntegral, ← law.disintegrates, Measure.lintegral_bind _ _
      (ENNRealMeasurable.mul inverseMeasurable readMeasurable), isDensity.eq_withDensity,
      lintegral_withDensity _ (finite_weight_measurable measurable)
        (Kernel.lintegral_measurable conditional
          (ENNRealMeasurable.mul inverseMeasurable readMeasurable)),
      extendedTarget, lintegral_withDensity _
        (finite_weight_measurable (Space.second_measurable _ _)) functionMeasurable,
      lintegral_semiproduct _ _ _
        (ENNRealMeasurable.mul (finite_weight_measurable (Space.second_measurable _ _))
          functionMeasurable)]
    refine lintegral_congr _ fun point => ?_
    have held := lintegral_holdsAt (law.pinned point)
      (function := fun pair => ENNReal.mul (inverseMeanWeight lanes pair.2)
        (function (pair.1, value pair)))
      (ENNRealMeasurable.mul (inverseMeasurable.comp (Space.second_measurable _ _))
        (functionMeasurable.comp jointMeasurable))
    rw [held, readEstimate_apply, lintegral_map _ _ _
      (ENNRealMeasurable.mul (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))
        (functionMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ point)
          (MeasurableMap.identity nonnegativeBorel)))),
      ← lintegral_smul _ _ (ENNRealMeasurable.mul inverseMeasurable
        (functionMeasurable.comp (jointMeasurable.comp (Kernel.pair_left_measurable point))))]
    refine lintegral_congr _ fun marked => ?_
    change ENNReal.mul (ENNReal.finite (density point))
        (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (meanWeight lanes marked.1))) _) = _
    rw [← ENNReal.mul_assoc, ENNReal.finite_mul_finite]

end

end Probability.Inference
