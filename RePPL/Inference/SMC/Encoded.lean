module

public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.SMC.Forms.Population
public import RePPL.Inference.SMC.Forms.PseudoMarginal

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Encoded

open Probability.Measure
open Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Space

section

variable {α : Type} {context : Ctx} {ty : Ty}

/-- The class form of `ChurchChainAnswer`. -/
abbrev ChurchChainAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {grade : Grade} (program : Code context grade ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  SMC.Forms.PseudoMarginal.ChurchChainAnswer source environment result encoding.encode
    encoding.measurable program

/-- The class form of `ChurchPopulationUpToConstantAnswer`. -/
abbrev ChurchPopulationUpToConstantAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (count : Nat) [NeZero count]
    (scored : context ⊢ Measure ty) (encoding : Encoding source environment := by infer_encoding) :=
  SMC.Forms.Population.ChurchPopulationUpToConstantAnswer source environment result encoding.encode
    encoding.measurable count scored

end

end RePPL.Inference.Exact.Encoded
