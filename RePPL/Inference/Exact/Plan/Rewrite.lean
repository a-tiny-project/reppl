module

public import RePPL.Inference.Exact.Plan
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Plan

open Probability.Measure Probability.Measure.Real Probability.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α}

@[trust_claim] theorem lawRefinesReading {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program rewritten : Code context grade ty}
    (refines : Meaning.Rewrite.LawRefines program rewritten)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result rewritten :=
  ⟨(refines _ reading.safe).elim fun safe _ => safe⟩

@[trust_claim] theorem lawRefinesReading_kernel {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program rewritten : Code context grade ty}
    (refines : Meaning.Rewrite.LawRefines program rewritten)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    (lawRefinesReading refines reading).kernel = reading.kernel := by
  obtain ⟨rewrittenReading, same⟩ := refines.kernel reading
  exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr
    (lawRefinesReading refines reading) rewrittenReading rfl).trans (Kernel.ext same)

@[macro_inline, trust_claim] def Deliverable.ofLawRefines {context : Ctx} {ty : Ty} {grade sourceGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program rewritten : Code context sourceGrade ty}
    (refines : Meaning.Rewrite.LawRefines program rewritten)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (delivery : Deliverable environment result grade (lawRefinesReading refines reading).kernel) :
    Deliverable environment result grade reading.kernel :=
  delivery.transport (lawRefinesReading_kernel refines reading)

@[macro_inline, trust_claim] def DeliverableAt.ofLawRefines {context : Ctx} {ty : Ty} {grade sourceGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {program rewritten : Code context sourceGrade ty}
    (refines : Meaning.Rewrite.LawRefines program rewritten)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (delivery : DeliverableAt environment result grade encode measurable
      (lawRefinesReading refines reading).kernel) :
    DeliverableAt environment result grade encode measurable reading.kernel :=
  DeliverableAt.ofRewrite (domain := fun _ => True) reading (lawRefinesReading refines reading)
    (fun input _ => congrArg (fun kernel => kernel input) (lawRefinesReading_kernel refines reading).symm)
    (fun _ => trivial) delivery


end RePPL.Inference.Exact.Plan
