module

public import RePPL.Ch.Carrier.Base
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.PAP.Analytic

@[trust_claim] theorem expPositive_val (value : Base.base.Refined .all) :
    (Syntax.Core.UnaryOp.eval Base.base .exp value).val = Probability.Analysis.exp value.val :=
  rfl

@[trust_claim] theorem positivePi_val (_value : Base.base.Refined .all) :
    (Syntax.Core.NullaryOp.eval Base.base .pi).val = Probability.Analysis.pi :=
  rfl

end RePPL.Ch.Carrier.PAP.Analytic
