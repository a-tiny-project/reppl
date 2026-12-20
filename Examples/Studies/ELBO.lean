module

public import Examples.Studies.ELBO.Models
public import Examples.Studies.ELBO.Gaussian
public import Examples.Studies.ELBO.GaussianScale
public import Examples.Studies.ELBO.Mixture
public import Examples.Studies.ELBO.Logistic
public import Examples.Studies.ELBO.Gradient.Gaussian
public import Examples.Studies.ELBO.Gradient.GaussianScale
public import Examples.Studies.ELBO.Gradient.Mixture

@[expose] public section

namespace Examples.Studies.ELBO

abbrev gaussianELBO := Models.Gaussian.elbo

noncomputable abbrev gaussianGradient := Gaussian.gradient

abbrev gaussianScaleELBO := Models.GaussianScale.elbo

noncomputable abbrev gaussianScaleGradient := GaussianScale.gradient

abbrev mixtureELBO := Models.Mixture.elbo

noncomputable abbrev mixtureGradient := Mixture.gradient

abbrev logisticELBO := @Models.Logistic.elbo

noncomputable abbrev logisticGradient := Logistic.gradient

end Examples.Studies.ELBO
