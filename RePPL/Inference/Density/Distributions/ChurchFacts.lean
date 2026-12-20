module

public import RePPL.Distributions.Prelude.Categorical
public import RePPL.Distributions.Categorical.Runtime.Call
public import RePPL.Distributions.DiagonalNormal.Code
public import RePPL.Distributions.GaussianVector.Factor
public import RePPL.Distributions.GaussianVector.Field
public import RePPL.Inference.Density.Distributions.Normal
public import RePPL.Inference.Density.Distributions.NormalCeiling
public import RePPL.Inference.Exact.Distributions.NormalAnswers
public import RePPL.Inference.Density.Registry
public import RePPL.Inference.Density.Distributions.GammaLaws
meta import RePPL.Inference.Density.Distributions.GammaLaws
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # `@[church]` registrations for pure distribution laws

Registers the `@[church]` summary facts of Layer 2 `Distributions` samplers
inside `Inference.Density`, keeping `RePPL.Distributions` independent of
`RePPL.Inference`. -/

attribute [church] RePPL.Distributions.Prelude.Categorical.categorical_law
attribute [church] RePPL.Distributions.Categorical.Runtime.Call.call_kernel_precomp
attribute [church] RePPL.Distributions.DiagonalNormal.Code.diagonalNormal_safe
attribute [church] RePPL.Distributions.GaussianVector.Factor.factor_safe
attribute [church] RePPL.Distributions.GaussianVector.Factor.factor_call_law
attribute [church] RePPL.Distributions.GaussianVector.Field.gaussianField_safe
