module

public import RePPL.Ch.Carrier.Base
public import Probability.Measure.Kernel.Pi.Recursive

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Core.RankType

/-- The well-order denoted by a natural or lexicographic rank type. -/
def order (base : Base) : {ty : Type.Ty} → RankType ty →
    Probability.Measure.Kernel.WellOrder (ty.denote base)
  | _, .nat => Probability.Measure.Kernel.WellOrder.nat
  | _, .product left right => (order base left).lex (order base right)

end RePPL.Ch.Syntax.Core.RankType
