module

public import Probability.Analysis.Gaussian.Cdf
public import Probability.Analysis.Logarithm.Basic

set_option autoImplicit false

namespace Probability.Analysis.Gaussian

open Probability.Measure.Real
open Probability.Analysis.Logarithm

noncomputable section

@[expose] public def logCdf (x : Carrier) : Carrier := logIntegral (cdf x)

end

end Probability.Analysis.Gaussian
