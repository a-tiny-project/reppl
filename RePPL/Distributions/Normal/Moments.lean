import Problib.Analysis.Gaussian.SecondMoment
import RePPL.Distributions.Normal
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- The centered-square observable depends on the same runtime mean as the family. -/
noncomputable def centeredSquare (parameters : Parameters) (value : Carrier) : Carrier :=
  mul (sub value parameters.val.1) (sub value parameters.val.1)

/-- The variance is a finite nonnegative integral, independently of any sampling algorithm. -/
@[trust_claim] theorem centeredSquare_integral (parameters : Parameters) :
    lintegral (kernel parameters) (fun value => ENNReal.ofReal (centeredSquare parameters value)) =
      ENNReal.ofReal parameters.val.2 :=
  Problib.Analysis.Gaussian.centered_second_moment _ _ parameters.property

/-- Finite positive and negative parts certify the signed variance request. -/
@[trust_claim] theorem variance_integral (parameters : Parameters) :
    HasRealIntegral (kernel parameters) (centeredSquare parameters) parameters.val.2 :=
  Problib.Analysis.Gaussian.variance_expectation _ _ parameters.property

/-- The raw second moment is variance plus squared mean. -/
noncomputable def secondMomentValue (parameters : Parameters) : Carrier :=
  add parameters.val.2 (mul parameters.val.1 parameters.val.1)

@[trust_claim] theorem second_moment_integral (parameters : Parameters) :
    HasRealIntegral (kernel parameters) (fun value => mul value value) (secondMomentValue parameters) :=
  Problib.Analysis.Gaussian.second_moment_expectation _ _ parameters.property

/-- Variance delivery retains the implementation's own realization obligation. -/
@[trust_claim] noncomputable def varianceAnswer {delivery : Ag.Interface (Parameters → Carrier)}
    (implementation : Ag.Realizer delivery (fun parameters => parameters.val.2)) :
    Ag.Answer (Ag.identitySubject (Kernel parameterSpace borel))
      (Ag.Continuous.realIntegralRequest delivery centeredSquare) kernel :=
  Ag.Continuous.realIntegralAnswer (S := Ag.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl variance_integral implementation

/-- Raw second-moment delivery requires realization of its arithmetic expression. -/
@[trust_claim] noncomputable def secondMomentAnswer {delivery : Ag.Interface (Parameters → Carrier)}
    (implementation : Ag.Realizer delivery secondMomentValue) :
    Ag.Answer (Ag.identitySubject (Kernel parameterSpace borel))
      (Ag.Continuous.realIntegralRequest delivery (fun _ value => mul value value)) kernel :=
  Ag.Continuous.realIntegralAnswer (S := Ag.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl second_moment_integral implementation

/-- Exact semantic variance delivery, with no residual analytic premises. -/
@[trust_claim] noncomputable def variance := varianceAnswer
  (delivery := Ag.Continuous.semanticValue (Parameters → Carrier))
  ⟨(fun parameters => parameters.val.2), rfl⟩

/-- Exact semantic second-moment delivery. Native arithmetic accuracy is a separate contract. -/
@[trust_claim] noncomputable def secondMoment := secondMomentAnswer
  (delivery := Ag.Continuous.semanticValue (Parameters → Carrier))
  ⟨secondMomentValue, rfl⟩

@[trust_claim] theorem variance_sampling_agree : variance.target = semanticSampling.target :=
  Ag.Answer.target_eq variance semanticSampling

@[trust_claim] theorem secondMoment_density_agree : secondMoment.target = semanticDensity.target :=
  Ag.Answer.target_eq secondMoment semanticDensity

end RePPL.Distributions.Normal
