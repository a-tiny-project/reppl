module

public import RePPL.Inference.Exact.Deterministic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Code

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Exact.Deterministic Probability.Measure

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

@[macro_inline] def densityCodeOfValue {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference) :
    ChurchDensityCodeAnswer source environment result encode measurable grade program
      reference where
  exhibit := density.exhibit.toCode
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := density.holds
    exact ⟨target, witness, denotes, satisfied,
      (densityValueRealizer (environment := environment) (point := result)
        ⟨density.exhibit, realizes⟩).realization⟩

end RePPL.Inference.Density.Code
