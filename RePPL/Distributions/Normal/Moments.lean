module

public import Probability.Analysis.Gaussian.SecondMoment
public import RePPL.Distributions.Normal
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Moments

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- The centered-square observable depends on the same runtime mean as the family. -/
noncomputable def centeredSquare (parameters : Parameters) (value : Carrier) : Carrier :=
  mul (sub value parameters.val.1) (sub value parameters.val.1)

/-- The variance is a finite nonnegative integral, independently of any sampling algorithm. -/
@[trust_claim] theorem centeredSquare_integral (parameters : Parameters) :
    lintegral (kernel parameters) (fun value => ENNReal.ofReal (centeredSquare parameters value)) =
      ENNReal.ofReal parameters.val.2 :=
  Probability.Analysis.Gaussian.centered_second_moment _ _ parameters.property

/-- Finite positive and negative parts certify the signed variance request. -/
@[trust_claim] theorem variance_integral (parameters : Parameters) :
    HasRealIntegral (kernel parameters) (centeredSquare parameters) parameters.val.2 :=
  Probability.Analysis.Gaussian.variance_expectation _ _ parameters.property

/-- The raw second moment is variance plus squared mean. -/
noncomputable def secondMomentValue (parameters : Parameters) : Carrier :=
  add parameters.val.2 (mul parameters.val.1 parameters.val.1)

@[trust_claim] theorem second_moment_integral (parameters : Parameters) :
    HasRealIntegral (kernel parameters) (fun value => mul value value)
      (secondMomentValue parameters) :=
  Probability.Analysis.Gaussian.second_moment_expectation _ _ parameters.property

end RePPL.Distributions.Normal.Moments
