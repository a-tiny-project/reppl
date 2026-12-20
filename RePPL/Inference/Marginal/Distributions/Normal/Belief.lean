module

public import Probability.Measure.Integral.Density.Change
public import RePPL.Inference.Marginal.Distributions.Normal.Family
public import RePPL.Distributions.Normal.Conjugate

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Normal.Belief

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Probability Probability.QuasiBorel Probability.Measure
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe)

noncomputable def belief : Hom (space (.product (.real .all) (.real .positive)))
    (SFinite.object (space (.real .all))) :=
  Inference.Marginal.Distributions.Normal.Family.normalDraw.drawLaw

theorem belief_reading (statistic : (space (.product (.real .all) (.real .positive))).Carrier) :
    lawMeasure .sfin (.real .all) (belief statistic) =
      (Analysis.Gaussian.law statistic.1.val statistic.2.val).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable :=
  (Inference.Marginal.Distributions.Normal.Family.normalDraw.drawLaw_reading
      (⟨gaussian_safe⟩ : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
        RePPL.Distributions.Normal.Polar.Family.Kernel.parameterEnvironment (.real .all) gaussian)
      (fun point => (point, ())) (fun _ => rfl) statistic).trans
    (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_kernel_at _ _)

noncomputable def lebesgue : SFinite.Law (space (.real .all)) :=
  (SFinite.Presentation.total (space := space (.real .all)) Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable Measure.Real.volume Measure.Real.volumeSFinite).toLaw

theorem lebesgue_reading :
    lawMeasure .sfin (.real .all) lebesgue =
      Measure.Real.volume.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  rw [lawMeasure_eq]
  change (SFinite.Presentation.total (space := space (.real .all)) Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable Measure.Real.volume Measure.Real.volumeSFinite).toMeasure.map
      _ _ = _
  rw [SFinite.Presentation.total_toMeasure, Measure.map_comp]
  rfl

theorem belief_density (statistic : (space (.product (.real .all) (.real .positive))).Carrier)
    (density : Hom (space (.real .all)) SFinite.weightSpace)
    (reads : ∀ value : (space (.real .all)).Carrier, density value =
      Real.ENNReal.finite (Analysis.Gaussian.density statistic.1.val statistic.2.val value.val)) :
    belief statistic = SFinite.weight density lebesgue := by
  apply lawMeasure_injective .sfin (.real .all)
  rw [belief_reading, lawMeasure_weight, lebesgue_reading]
  have densityMeasurable : ENNRealMeasurable (Syntax.FirstOrder.real .all).space
      (fun entry => density (Space.Comparison.ofAtomic (.real .all) entry)) :=
    ENNRealMeasurable.comp (SFinite.weight_measurable density) (ofAtomic_measurable (.real .all))
  refine Eq.trans ?_ (Measure.map_withDensity _ _ Carrier.Stock.Real.realLift_measurable densityMeasurable)
  refine congrArg (fun measure => Measure.map measure Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable) ?_
  rw [Analysis.Gaussian.law_eq_withDensity _ _ statistic.2.property]
  exact congrArg _ (funext fun point =>
    (reads (Space.Comparison.ofAtomic (.real .all) (Carrier.Stock.Real.realLift point))).symm)

end RePPL.Inference.Marginal.Distributions.Normal.Belief
