module

public import RePPL.Inference.Exact.Plan

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Reference

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Probability.Measure

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

@[macro_inline] def densityExhibit {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference) : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg) :=
  density.exhibit

@[macro_inline] def densityValueOfReferenceEq {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {program : Code context grade ty} {reference other : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference)
    (same : other = reference) :
    ChurchDensityAnswer source environment result encode measurable grade program other where
  exhibit := densityExhibit density
  holds := by
    rw [same]
    exact density.holds

end RePPL.Inference.Density.Reference
