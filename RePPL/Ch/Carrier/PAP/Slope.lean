module

public import RePPL.Ch.Carrier.PAP.Analytic
public import Probability.Analysis.Exponential.Derivative
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.PAP.Slope

open Probability.Real Probability.Analysis.Real
open Probability.Real.Construction.Dedekind

noncomputable def expSlope (point : selection.Carrier) : selection.Carrier :=
  (Syntax.Core.UnaryOp.eval Base.base .exp ⟨point, trivial⟩).val

@[trust_claim] def ExpSmooth (_point : selection.Carrier) : Prop := True

@[trust_claim] theorem exp_hasDerivative {point : selection.Carrier} (_smooth : ExpSmooth point) :
    HasDerivative (fun value => (Syntax.Core.UnaryOp.eval Base.base .exp ⟨value, trivial⟩).val)
      point (expSlope point) := by
  exact Probability.Analysis.hasDerivative_exp point

@[trust_claim] theorem expSlope_continuous {point : selection.Carrier} (smooth : ExpSmooth point) :
    Approaches (fun displacement => expSlope (add point displacement)) (expSlope point) :=
  hasDerivative_continuous (exp_hasDerivative smooth)

noncomputable def nullarySlope {domain : Syntax.Type.Domain}
    (_op : Syntax.Core.NullaryOp (.real domain)) (_point : selection.Carrier) : selection.Carrier :=
  zero

@[trust_claim] def NullarySmooth {domain : Syntax.Type.Domain}
    (_op : Syntax.Core.NullaryOp (.real domain)) (_point : selection.Carrier) : Prop :=
  True

@[trust_claim] theorem nullary_hasDerivative {domain : Syntax.Type.Domain}
    {op : Syntax.Core.NullaryOp (.real domain)} {point : selection.Carrier}
    (_smooth : NullarySmooth op point) :
    HasDerivative (fun _ : selection.Carrier => (Syntax.Core.NullaryOp.eval Base.base op).val) point
      (nullarySlope op point) :=
  hasDerivative_const (Syntax.Core.NullaryOp.eval Base.base op).val point

@[trust_claim] theorem nullarySlope_continuous {domain : Syntax.Type.Domain}
    {op : Syntax.Core.NullaryOp (.real domain)} {point : selection.Carrier}
    (_smooth : NullarySmooth op point) :
    Approaches (fun displacement => nullarySlope op (add point displacement))
      (nullarySlope op point) :=
  approaches_const zero

end RePPL.Ch.Carrier.PAP.Slope
