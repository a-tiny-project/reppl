module

public import RePPL.Inference.Core.Answer
public import RePPL.Inference.Core.Request
public import RePPL.Inference.Core.Interpreted
public import RePPL.Inference.Core.ProgramRewrite
public import RePPL.Ch.Carrier.Space
public import RePPL.Ch.Meaning.Safe
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Syntax.FirstOrder
public import RePPL.Ch.Syntax.Type
public import RePPL.Ch.Syntax.Type.Grade
public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Prelude.Categorical
public import RePPL.Distributions.Prelude.Normal
public import RePPL.Distributions.Prelude.Uniform
public import RePPL.Distributions.Normal.Likelihood

/-! # Names available with `open RePPL`

`open RePPL` lets us refer to distributions such as `bernoulli`, `uniform`,
`normal` and `categorical` by their short names. It also brings
`normalDensity`, the program types (`Ty`, `Grade`, `Ctx`, `Val`, `Code` and
`Phrase`), the judgments `Safe`, `FirstOrder` and `FirstOrderContext`, and the
inference interfaces `Request`, `Answer` and `Interpreted` into scope. -/

@[expose] public section

namespace RePPL

export Ch.Syntax.Type (Ty Grade Grade.join)
export Ch.Syntax.Core (Ctx Code Val Phrase Var Pure Env Code.ret Code.bind)
export Ch.Meaning (Safe)
export Ch.Syntax (FirstOrder)
export Ch.Carrier.Space (FirstOrderContext)
export Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
export Inference.Core.Request (request Interface Iface Realizes Sat)
export Inference.Core (Request Answer Interpreted ProgramRewrite)
export Inference.Core.Answer (Sem Src Subject)
export Distributions.Prelude.Bernoulli (bernoulli)
export Distributions.Prelude.Uniform (uniform)
export Distributions.Prelude.Normal (normal)
export Distributions.Normal.Likelihood (normalDensity)
export Distributions.Prelude.Categorical (categorical)

namespace Inference.Algorithms
export Core (Interpreted)
end Inference.Algorithms

end RePPL
