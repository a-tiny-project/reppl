module

public import RePPL.Inference.Marginal.Distributions.Normal.Arithmetic
public import RePPL.Inference.Marginal.Distributions.Normal.Belief
public import Probability.Analysis.Gaussian.Network.Scalar
import Probability.Real.Grind

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Normal.Absorption

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Probability Probability.QuasiBorel Probability.Measure
open RePPL.Inference.Marginal
open Probability.Real.Construction.Dedekind (add mul sub div zero mul_self_nonnegative)
open RePPL.Inference.Marginal.Distributions.Normal.Arithmetic
open Carrier.Stock.Real (realLift realLift_measurable)

theorem clamp_square (value : Point) :
    Probability.Real.NNReal.toReal (Probability.Real.NNReal.ofReal (mul value.val value.val)) =
      mul value.val value.val :=
  Probability.Real.NNReal.toReal_ofReal (mul_self_nonnegative _)

theorem spreadVar_val (emission : Point) (variance : Scale) (statistic : Statistic) :
    (spreadVar emission variance statistic).val =
      add (mul (mul emission.val emission.val) statistic.2.val) variance.val := by
  show add variance.val
    (mul (Probability.Real.NNReal.toReal
      (Probability.Real.NNReal.ofReal (mul emission.val emission.val))) statistic.2.val) = _
  rw [clamp_square]
  real_grind

theorem leaf_scores_var (emission : Point) (variance : Scale) (observation : Point)
    (likelihood : Hom (space (.real .all)) SFinite.weightSpace)
    (reads : ∀ value, likelihood value = Real.ENNReal.finite (Analysis.Gaussian.density
      (times emission value).val variance.val observation.val))
    (statistic : Statistic) :
    SFinite.weight likelihood (Inference.Marginal.Distributions.Normal.Belief.belief statistic) =
      SFinite.scale _ (evidenceVar emission variance observation statistic,
        Inference.Marginal.Distributions.Normal.Belief.belief (updateVar emission variance observation statistic)) := by
  refine weight_eq_scale_of_reading (.real .all) (Inference.Marginal.Distributions.Normal.Belief.belief_reading statistic)
    (Inference.Marginal.Distributions.Normal.Belief.belief_reading _) ?_
  have weighted :
      (fun entry => likelihood (Space.Comparison.ofAtomic (.real .all) entry)) =
        fun entry : Point => Real.ENNReal.finite (Analysis.Gaussian.density
          (add zero (mul emission.val entry.val)) variance.val observation.val) :=
    funext fun entry => (reads _).trans (by
      rw [show add zero (mul emission.val entry.val) = mul emission.val entry.val by real_grind]
      rfl)
  have densityMeasurable : ENNRealMeasurable (Syntax.FirstOrder.real .all).space
      fun entry : Point => Real.ENNReal.finite (Analysis.Gaussian.density
        (add zero (mul emission.val entry.val)) variance.val observation.val) :=
    ENNRealMeasurable.comp (before := Subtype.val)
      (ENNRealMeasurable.comp
        (map := fun p : (Real.Construction.Dedekind.selection.Carrier ×
          Real.Construction.Dedekind.selection.Carrier) ×
            Real.Construction.Dedekind.selection.Carrier =>
          Real.ENNReal.finite (Analysis.Gaussian.density p.1.1 p.1.2 p.2))
        (before := fun value => ((add zero (mul emission.val value), variance.val),
          observation.val))
        Analysis.Gaussian.density_measurable
        (Space.pair_measurable
          (Space.pair_measurable (Analysis.Gaussian.affine_measurable emission.val zero)
            (MeasurableMap.constant _ _ _))
          (MeasurableMap.constant _ _ _)))
      (Carrier.Stock.Real.refinedInclusion .all).measurable
  refine (congrArg (Measure.withDensity _) weighted).trans ?_
  refine (Measure.map_withDensity _ realLift realLift_measurable densityMeasurable).symm.trans ?_
  refine (congrArg (fun measure => Measure.map measure realLift realLift_measurable)
    (Analysis.Gaussian.affine_score_collapse statistic.1.val statistic.2.val emission.val zero
      variance.val observation.val statistic.2.property variance.property)).trans ?_
  rw [Measure.map_smul]
  have evidenceEq : Real.ENNReal.finite (Analysis.Gaussian.density
      (add zero (mul emission.val statistic.1.val))
      (add (mul (mul emission.val emission.val) statistic.2.val) variance.val)
      observation.val) = evidenceVar emission variance observation statistic := by
    show _ = Real.ENNReal.finite (Analysis.Gaussian.density (mul emission.val statistic.1.val)
      (spreadVar emission variance statistic).val observation.val)
    rw [spreadVar_val, show add zero (mul emission.val statistic.1.val) =
      mul emission.val statistic.1.val by real_grind]
  have meanEq : Analysis.Gaussian.affineMean statistic.1.val statistic.2.val emission.val zero
      variance.val observation.val = (updateVar emission variance observation statistic).1.val := by
    show div (add (mul variance.val statistic.1.val)
        (mul (mul statistic.2.val emission.val) (sub observation.val zero)))
        (add (mul (mul emission.val emission.val) statistic.2.val) variance.val) =
      div (add (mul variance.val statistic.1.val)
        (mul (mul statistic.2.val emission.val) observation.val))
        (spreadVar emission variance statistic).val
    rw [spreadVar_val, show sub observation.val zero = observation.val by real_grind]
  have varianceEq : Analysis.Gaussian.affineVariance statistic.2.val emission.val variance.val =
      (updateVar emission variance observation statistic).2.val := by
    show div (mul statistic.2.val variance.val)
        (add (mul (mul emission.val emission.val) statistic.2.val) variance.val) =
      div (mul statistic.2.val variance.val) (spreadVar emission variance statistic).val
    rw [spreadVar_val]
  rw [evidenceEq, meanEq, varianceEq]

end RePPL.Inference.Marginal.Distributions.Normal.Absorption
