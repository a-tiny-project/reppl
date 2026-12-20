module

import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Core.Law

@[expose] public section

/-! # Lift decomposition cell (`Lift-R`)

Lifting a probability program `Phrase.lift program` to the s-finite grade keeps
its law unchanged (`Core.Law.lawDenotation_lift`). Registering the polymorphic
`Core.Answer.lift` at `CellKey.any` transports any law request across
`Phrase.lift` without changing the exhibit, ranked below the specialized
weighted/population lift cells (`SMC.Prefixes.liftWeighted`,
`SMC.Prefixes.weightedLift`, and `SMC.Prefixes.populationLift`). -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Lift

attribute [decompose lift any (rank := 850) (transport := answer)] RePPL.Inference.Core.Answer.lift

end RePPL.Inference.Weighted.Cells.Lift
