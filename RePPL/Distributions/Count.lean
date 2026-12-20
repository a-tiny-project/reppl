module
public import RePPL.Ch.Carrier.Stock.Discrete

import RePPL.Ch.Carrier.Stock
meta import Trust.Claim

@[expose] public section

/-! # Laws on the naturals

The stock reference on `ℕ` is Probability's counting measure (`counting_stock`). A
block whose law lives on `ℕ` states its mass against the stock reference and
reads it as counting through this one equation.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Count

open RePPL.Ch RePPL.Ch.Syntax.Countable
open Probability.Measure

/-- The stock reference on `ℕ` is the counting measure. -/
@[trust_claim] theorem counting_stock :
    (Carrier.Stock.Discrete.discrete Enumeration.nat).measure = Measure.counting := by
  show Measure.countingOn Enumeration.nat.decode Enumeration.nat.encode
      Enumeration.nat.decode_encode Enumeration.nat.encode_decode = Measure.counting
  exact Measure.countingOn_unique _ _ _ _ Measure.counting_singleton

end RePPL.Distributions.Count
