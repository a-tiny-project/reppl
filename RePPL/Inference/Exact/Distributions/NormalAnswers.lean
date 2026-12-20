module

public import RePPL.Distributions.Normal
public import RePPL.Distributions.Normal.Moments
public import RePPL.Inference.Exact.Requests
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal

open Probability.Measure Probability.Measure.Real Probability.Real

/-- Density delivery in an arbitrary interface still requires a realizer for
that interface. Choosing executable delivery does not manufacture its proof. -/
@[trust_claim] noncomputable def densityAnswer
    {delivery : Inference.Core.Request.Interface (Parameters → Carrier → ENNReal)}
    (implementation : Inference.Core.Request.Realizer delivery densityCertificate.density) :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
      (Inference.Exact.Requests.densityRequest delivery reference) kernel :=
  Inference.Exact.Requests.densityAnswer (S := Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl densityCertificate implementation

/-- Sampling delivery keeps the selected decoder's realization separate from
its probability law. -/
@[trust_claim] noncomputable def samplingAnswer (selection : Kernel.Randomizer kernel)
    {delivery : Inference.Core.Request.Interface (Parameters × UnitInterval → Carrier)}
    (implementation : Inference.Core.Request.Realizer delivery selection.function) :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
      (Inference.Exact.Requests.samplingRequest delivery) kernel :=
  Inference.Exact.Requests.samplingAnswer (S := Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl selection implementation

/-- An exact semantic density answer with no undisclosed mathematical premises.
Its exhibit is a noncomputable Lean function, not generated machine code. -/
@[trust_claim] noncomputable def semanticDensity :=
  densityAnswer (delivery := Inference.Exact.Requests.semanticValue (Parameters → Carrier → ENNReal))
    ⟨densityCertificate.density, rfl⟩

/-- An exact semantic sampling answer. Its exhibit is the noncomputable decoder;
this does not satisfy an executable-sampling request. -/
@[trust_claim] noncomputable def semanticSampling :=
  samplingAnswer decoderCertificate
    (delivery := Inference.Exact.Requests.semanticValue (Parameters × UnitInterval → Carrier))
    ⟨decoderCertificate.function, rfl⟩

/-- Different requests retain one and the same source kernel. -/
@[trust_claim] theorem answers_agree : semanticDensity.target = semanticSampling.target :=
  Inference.Core.Answer.target_eq semanticDensity semanticSampling

/-- The normalized mass is an exact constant, independently of the decoder. -/
@[trust_claim] noncomputable def mass :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
      (Inference.Exact.Requests.integralRequest (Inference.Exact.Requests.semanticValue (Parameters → ENNReal))
        (fun _ => ENNReal.one))
      kernel where
  exhibit := fun _ => ENNReal.one
  holds :=
    ⟨kernel, fun _ => ENNReal.one, rfl,
      (fun parameters => by
        rw [lintegral_const, (probability parameters).univ_eq_one, ENNReal.one_mul]),
      rfl⟩

/-- Delivering the mean in a chosen interface still requires realization of
the parameter projection, independently of the analytic integral certificate. -/
@[trust_claim] noncomputable def meanAnswer
    {delivery : Inference.Core.Request.Interface (Parameters → Carrier)}
    (implementation : Inference.Core.Request.Realizer delivery (fun parameters => parameters.val.1)) :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
      (Inference.Exact.Requests.realIntegralRequest delivery (fun _ x => x)) kernel :=
  Inference.Exact.Requests.realIntegralAnswer (S := Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl mean_integral implementation

/-- The exact expectation answer returns the mean parameter. Its finite signed
integral proof is independent of both density delivery and sampling delivery. -/
@[trust_claim] noncomputable def mean :=
  meanAnswer (delivery := Inference.Exact.Requests.semanticValue (Parameters → Carrier))
    ⟨(fun parameters => parameters.val.1), rfl⟩

/-- Sampling and the evaluated expectation concern exactly the same law. -/
@[trust_claim] theorem mean_sampling_agree : mean.target = semanticSampling.target :=
  Inference.Core.Answer.target_eq mean semanticSampling

namespace Moments

open Probability.Real.Construction.Dedekind

/-- Variance delivery retains the implementation's own realization obligation. -/
@[trust_claim] noncomputable def varianceAnswer
    {delivery : Inference.Core.Request.Interface (Parameters → Carrier)}
    (implementation : Inference.Core.Request.Realizer delivery (fun parameters => parameters.val.2)) :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
      (Inference.Exact.Requests.realIntegralRequest delivery centeredSquare) kernel :=
  Inference.Exact.Requests.realIntegralAnswer (S := Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl variance_integral implementation

/-- Raw second-moment delivery requires realization of its arithmetic expression. -/
@[trust_claim] noncomputable def secondMomentAnswer
    {delivery : Inference.Core.Request.Interface (Parameters → Carrier)}
    (implementation : Inference.Core.Request.Realizer delivery secondMomentValue) :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
      (Inference.Exact.Requests.realIntegralRequest delivery (fun _ value => mul value value)) kernel :=
  Inference.Exact.Requests.realIntegralAnswer (S := Inference.Core.Answer.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl second_moment_integral implementation

/-- Exact semantic variance delivery, with no residual analytic premises. -/
@[trust_claim] noncomputable def variance :=
  varianceAnswer (delivery := Inference.Exact.Requests.semanticValue (Parameters → Carrier))
    ⟨(fun parameters => parameters.val.2), rfl⟩

/-- Exact semantic second-moment delivery. Native arithmetic accuracy is a separate contract. -/
@[trust_claim] noncomputable def secondMoment :=
  secondMomentAnswer (delivery := Inference.Exact.Requests.semanticValue (Parameters → Carrier))
    ⟨secondMomentValue, rfl⟩

@[trust_claim] theorem variance_sampling_agree : variance.target = semanticSampling.target :=
  Inference.Core.Answer.target_eq variance semanticSampling

@[trust_claim] theorem secondMoment_density_agree : secondMoment.target = semanticDensity.target :=
  Inference.Core.Answer.target_eq secondMoment semanticDensity

end Moments

end RePPL.Distributions.Normal
