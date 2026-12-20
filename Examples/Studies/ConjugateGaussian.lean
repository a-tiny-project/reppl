module

public import Examples.Studies.ConjugateGaussian.Model
public import Examples.Studies.ConjugateGaussian.Requests
public import Examples.Studies.ConjugateGaussian.ADEV

@[expose] public section

namespace Examples.Studies.ConjugateGaussian

export Model (model prior posteriorGaussian posterior family posteriorDraw priorDraw predictive)

open RePPL.Inference.Core RePPL.Inference.Exact.Plan

request posteriorSampler : ExactSampler family := derive

export Requests (posteriorMean posteriorDensityAnswer likelihoodDensityAnswer ratioDensityAnswer
  predictiveSampler)

export ADEV (sensitivity)

end Examples.Studies.ConjugateGaussian
