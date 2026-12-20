module

public import RePPL.Inference.Marginal.Family
public import Probability.Inference.SecondMoment.Mean

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.CellFamily

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel Probability.Measure

variable {stat value obs : Ty} {F : CellFamily stat value obs}

theorem Absorbs.mean (absorbs : F.Absorbs) (statistic : (space stat).Carrier)
    (observation : (space obs).Carrier) :
    lintegral (F.drawLaw statistic).val (F.likelihoodAt observation) =
      F.weightAt observation statistic := by
  have masses := congrArg (SFinite.mass _) (absorbs statistic observation)
  rw [SFinite.mass_weight, SFinite.mass_scale] at masses
  have whole : SFinite.mass _ (F.drawLaw (F.moveAt observation statistic)) = Real.ENNReal.one :=
    (SFinite.ofProbability_probability _).univ_eq_one
  rw [whole, Real.ENNReal.mul_one] at masses
  exact masses

theorem Absorbs.square_le (absorbs : F.Absorbs) (statistic : (space stat).Carrier)
    (observation : (space obs).Carrier) :
    Real.ENNReal.le
      (Real.ENNReal.mul (F.weightAt observation statistic) (F.weightAt observation statistic))
      (lintegral (F.drawLaw statistic).val (fun latent =>
        Real.ENNReal.mul (F.likelihoodAt observation latent)
          (F.likelihoodAt observation latent))) := by
  have jensen := Probability.Inference.square_lintegral_le
    (measure := (F.drawLaw statistic).val) (SFinite.ofProbability_probability _)
    (SFinite.weight_measurable (F.likelihoodAt observation))
  rw [absorbs.mean statistic observation] at jensen
  exact jensen

end RePPL.Inference.Marginal.CellFamily
