module

public import Probability.Inference.SecondMoment
public import Probability.Real.Grind

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace Probability.Inference

open Probability.Real Probability.Measure
open Probability.Real.Construction

universe u
variable {α : Type u}

theorem twice_mul_le (center weight : NNReal) :
    NNReal.le (NNReal.add (NNReal.mul center weight) (NNReal.mul center weight))
      (NNReal.add (NNReal.mul center center) (NNReal.mul weight weight)) := by
  have square := Dedekind.mul_self_nonnegative (Dedekind.sub center.toReal weight.toReal)
  show Dedekind.le
    (Dedekind.add (Dedekind.mul center.toReal weight.toReal)
      (Dedekind.mul center.toReal weight.toReal))
    (Dedekind.add (Dedekind.mul center.toReal center.toReal)
      (Dedekind.mul weight.toReal weight.toReal))
  real_grind

theorem le_one_add_square (weight : NNReal) :
    NNReal.le weight (NNReal.add NNReal.one (NNReal.mul weight weight)) := by
  have square := Dedekind.mul_self_nonnegative (Dedekind.sub weight.toReal Dedekind.one)
  have nonnegative : Dedekind.le Dedekind.zero weight.toReal := weight.property
  show Dedekind.le weight.toReal
    (Dedekind.add Dedekind.one (Dedekind.mul weight.toReal weight.toReal))
  real_grind

theorem twice_mul_le_extended (center : NNReal) (value : ENNReal) :
    ENNReal.le
      (ENNReal.add (ENNReal.mul (ENNReal.finite center) value)
        (ENNReal.mul (ENNReal.finite center) value))
      (ENNReal.add (ENNReal.finite (NNReal.mul center center)) (ENNReal.mul value value)) := by
  cases value with
  | finite value =>
    rw [ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
    exact twice_mul_le center value
  | top =>
    rw [ENNReal.top_mul_top, ENNReal.add_top]
    exact ENNReal.le_top _

theorem le_one_add_square_extended (value : ENNReal) :
    ENNReal.le value (ENNReal.add ENNReal.one (ENNReal.mul value value)) := by
  cases value with
  | finite value =>
    rw [ENNReal.finite_mul_finite]
    exact le_one_add_square value
  | top =>
    rw [ENNReal.top_mul_top, ENNReal.add_top]
    exact ENNReal.le_top _

theorem square_lintegral_le {space : Space α} {measure : Measure space}
    (probability : Measure.IsProbability measure) {function : α → ENNReal}
    (measurable : ENNRealMeasurable space function) :
    ENNReal.le
      (ENNReal.mul (lintegral measure function) (lintegral measure function))
      (lintegral measure (fun input => ENNReal.mul (function input) (function input))) := by
  have squareMeasurable : ENNRealMeasurable space
      (fun input => ENNReal.mul (function input) (function input)) :=
    measurable.mul measurable
  generalize squareEq :
    lintegral measure (fun input => ENNReal.mul (function input) (function input)) = square
  cases square with
  | top => exact ENNReal.le_top _
  | finite square =>
    generalize meanEq : lintegral measure function = mean
    cases mean with
    | top =>
      have bound := lintegral_mono measure
        (lower := function)
        (upper := fun input =>
          ENNReal.add ENNReal.one (ENNReal.mul (function input) (function input)))
        (fun input => le_one_add_square_extended (function input))
      rw [lintegral_add measure (ENNRealMeasurable.constant space ENNReal.one)
        squareMeasurable, lintegral_const, probability.univ_eq_one, ENNReal.mul_one, meanEq,
        squareEq] at bound
      exact False.elim bound
    | finite mean =>
      have scaledMeasurable : ENNRealMeasurable space
          (fun input => ENNReal.mul (ENNReal.finite mean) (function input)) :=
        (ENNRealMeasurable.constant space (ENNReal.finite mean)).mul measurable
      have bound := lintegral_mono measure
        (lower := fun input =>
          ENNReal.add (ENNReal.mul (ENNReal.finite mean) (function input))
            (ENNReal.mul (ENNReal.finite mean) (function input)))
        (upper := fun input =>
          ENNReal.add (ENNReal.finite (NNReal.mul mean mean))
            (ENNReal.mul (function input) (function input)))
        (fun input => twice_mul_le_extended mean (function input))
      rw [lintegral_add measure scaledMeasurable scaledMeasurable,
        lintegral_smul measure (ENNReal.finite mean) measurable, meanEq,
        lintegral_add measure
          (ENNRealMeasurable.constant space (ENNReal.finite (NNReal.mul mean mean)))
          squareMeasurable,
        lintegral_const, probability.univ_eq_one, ENNReal.mul_one, squareEq,
        ENNReal.finite_mul_finite] at bound
      rw [ENNReal.finite_mul_finite]
      exact NNReal.add_le_add_left_iff.mp bound

theorem UnbiasedEstimate.secondMoment_le {space : Space α} (proposal : Measure space)
    {density : α → NNReal} (densityMeasurable : MeasurableMap space nonnegativeBorel density)
    {estimate : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate (fun input => ENNReal.finite (density input)) estimate)
    {function : α → ENNReal} (measurable : ENNRealMeasurable space function) :
    ENNReal.le
      (lintegral (secondMoment (proposal.map (fun input => (input, density input))
        (Space.pair_measurable (MeasurableMap.identity space) densityMeasurable))) function)
      (lintegral (secondMoment (proposal.semiproduct estimate
        (Kernel.IsSFinite.ofMarkov unbiased.probability))) function) := by
  have weightMeasurable : ENNRealMeasurable nonnegativeBorel
      (fun weight : NNReal => ENNReal.finite weight) :=
    finite_weight_measurable (MeasurableMap.identity nonnegativeBorel)
  rw [secondMoment_importance proposal densityMeasurable,
    lintegral_withDensity proposal
      (finite_weight_measurable (weight_mul_measurable densityMeasurable densityMeasurable))
      measurable,
    lintegral_secondMoment _ measurable,
    lintegral_semiproduct _ _ _ (((drawWeight_measurable space).mul
      (drawWeight_measurable space)).mul (measurable.comp (draw_value_measurable space)))]
  apply lintegral_mono
  intro input
  show ENNReal.le
    (ENNReal.mul (ENNReal.finite (NNReal.mul (density input) (density input))) (function input))
    (lintegral (estimate input) (fun weight =>
      ENNReal.mul (ENNReal.mul (ENNReal.finite weight) (ENNReal.finite weight)) (function input)))
  have inner : lintegral (estimate input) (fun weight =>
      ENNReal.mul (ENNReal.mul (ENNReal.finite weight) (ENNReal.finite weight)) (function input)) =
      ENNReal.mul (function input)
        (lintegral (estimate input) (fun weight =>
          ENNReal.mul (ENNReal.finite weight) (ENNReal.finite weight))) := by
    rw [← lintegral_smul (estimate input) (function input)
      (weightMeasurable.mul weightMeasurable)]
    exact lintegral_congr _ fun weight => ENNReal.mul_comm _ _
  have meanEq : lintegral (estimate input) (fun weight => ENNReal.finite weight) =
      ENNReal.finite (density input) := unbiased.mean_eq input
  have jensen := square_lintegral_le (unbiased.probability input) weightMeasurable
  rw [meanEq, ENNReal.finite_mul_finite] at jensen
  rw [inner, ENNReal.mul_comm (function input)]
  exact ENNReal.mul_le_mul_right jensen (function input)

end Probability.Inference
