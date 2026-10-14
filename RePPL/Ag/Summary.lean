import RePPL.Ag.Math

/-! The Uniform-threshold summary.

The law is an explicit field of the selected premise record. It retains the
original Uniform-bind joint, not a replacement Boolean trace.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch

def Ch.uniformThreshold (semantics : Semantics) (math : MathPremises semantics)
    {context : Ctx} (threshold : IntervalLiteral) :
    TableRep semantics (Ch.Code.flip (context := context) threshold) where
  table _ := bernoulli (Finite.base.intervalLiteral threshold)
  evaluation := math.uniformThreshold context threshold

end RePPL.Ag
