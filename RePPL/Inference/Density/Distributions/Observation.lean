module

public import RePPL.Inference.Density.Distributions.Law
public import RePPL.Inference.Density.Observation
public meta import RePPL.Inference.Density.Observation
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.Observation

open RePPL.Distributions RePPL.Ch Probability
open RePPL.Inference.Density.Distributions.Law

@[observation, trust_claim] theorem normal :
    IsLikelihood Prelude.Normal.normal Normal.Likelihood.normalDensity :=
  ⟨rfl, normalBaseAt, rfl, rfl⟩

ch def bernoulliMass (p : 𝕀) (heads : 𝔹) ⊢ ℝ≥0 :=
  if heads then (p : ℝ≥0) else toNNReal (1 - toReal p)

@[observation, trust_claim] theorem bernoulli :
    IsLikelihood Prelude.Bernoulli.bernoulli bernoulliMass :=
  ⟨rfl, bernoulliBaseAt, rfl, rfl⟩

ch def gaussianDensity (parameters : ℝ × ℝ>0) (point : ℝ) ⊢ ℝ≥0 :=
  Normal.Formula.gaussianWeight point parameters.1 parameters.2

@[observation, trust_claim] theorem gaussian :
    IsLikelihood Normal.Polar.Family.Kernel.gaussian gaussianDensity :=
  ⟨rfl, gaussianBaseAt, rfl, rfl⟩

@[safe_rule] theorem gaussianDensity_safe : Meaning.Safe gaussianDensity Measure.Set.univ :=
  gaussian.safe

@[observation, trust_claim] theorem gaussianDirect :
    IsLikelihood Normal.Direct.Code.gaussianDirect gaussianDensity :=
  ⟨rfl, gaussianDirectBaseAt, rfl, rfl⟩

def exponentialDensity : [ℝ>0, ℝ] ⊢ ℝ≥0 := ch% rate, point ⊢ Exponential.densityValue rate

@[observation, trust_claim] theorem exponential :
    IsLikelihood Exponential.Code.exponential exponentialDensity :=
  ⟨rfl, exponentialBaseAt, rfl, rfl⟩

@[safe_rule] theorem exponentialDensity_safe : Meaning.Safe exponentialDensity Measure.Set.univ :=
  exponential.safe

def gammaDensity : [ℝ>0, ℝ>0, ℝ>0] ⊢ ℝ≥0 :=
  ch% shape, rate, point ⊢ GammaRealizer.densityValue shape rate

@[observation, trust_claim] theorem gamma :
    IsLikelihood Gamma.Code.gamma gammaDensity :=
  ⟨rfl, gammaBaseAt, rfl, rfl⟩

@[safe_rule] theorem gammaDensity_safe : Meaning.Safe gammaDensity Measure.Set.univ :=
  gamma.safe

def gammaRatioDensity : [ℝ>0, ℝ>0, ℝ>0] ⊢ ℝ≥0 :=
  ch% first, second, point ⊢ BetaRealizer.densityValue first second

@[observation, trust_claim] theorem gammaRatio :
    IsLikelihood Beta.Code.gammaRatio gammaRatioDensity :=
  ⟨rfl, gammaRatioBaseAt, rfl, rfl⟩

@[safe_rule] theorem gammaRatioDensity_safe : Meaning.Safe gammaRatioDensity Measure.Set.univ :=
  gammaRatio.safe

def betaDensity : [ℝ>0, ℝ>0, 𝕀] ⊢ ℝ≥0 :=
  ch% first, second, point ⊢ BetaRealizer.unitDensityValue first second

@[observation, trust_claim] theorem beta :
    IsLikelihood Beta.Code.beta betaDensity :=
  ⟨rfl, betaBaseAt, rfl, rfl⟩

@[safe_rule] theorem betaDensity_safe : Meaning.Safe betaDensity Measure.Set.univ :=
  beta.safe

end RePPL.Inference.Density.Distributions.Observation
