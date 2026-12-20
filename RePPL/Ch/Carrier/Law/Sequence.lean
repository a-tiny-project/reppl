module

public import Probability.Measure.StandardBorel.Pi
public import RePPL.Ch.Carrier.Law.Giry
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Law.Sequence

open Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Measure.Real (borel unitBorel uniform01)

universe u

end RePPL.Ch.Carrier.Law.Sequence
