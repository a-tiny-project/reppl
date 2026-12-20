module

public import RePPL.Inference.Exact.Requests
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import Probability.Measure.Kernel.Precomp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Church

open Probability.Measure
open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- Deliver a family of measures as inspectable λCh program syntax. The
parameters live in measurable space `source`, and `encode` maps each parameter
into a program environment, with `measurable` proving that map measurable.
`environment` and `result` provide the first-order measurable interpretations of
the context and result type, and `grade` selects the program's effect.

An exhibit realizes a kernel exactly when it has a safe first-order
interpretation and that interpretation, evaluated at each encoded parameter,
is the kernel. A kernel is a measurably parameterized measure. This certifies
source semantics. Lowering and native numerical execution require separate
evidence. -/
@[implicit_reducible, trust_claim] def churchFamily {α : Type} (source : Space α)
    {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (environment : Ch.Carrier.Space.FirstOrderContext context) (result : Ch.Syntax.FirstOrder ty)
    (grade : Ch.Syntax.Type.Grade) (encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base context)
    (measurable : MeasurableMap source environment.space encode) :
    Core.Request.Interface (Kernel source result.space) where
  Exhibit := Ch.Syntax.Core.Code context grade ty
  realizes program kernel :=
    ∃ reading : FirstOrderInterpretation environment result program,
      reading.kernel.precomp encode measurable = kernel

/-- A safe reading delivers its program's kernel at the encoded parameters. -/
@[trust_claim] theorem churchFamily_of {α : Type} {source : Space α} {context : Ch.Syntax.Core.Ctx}
    {ty : Ch.Syntax.Type.Ty} {environment : Ch.Carrier.Space.FirstOrderContext context}
    {result : Ch.Syntax.FirstOrder ty} {grade : Ch.Syntax.Type.Grade}
    {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base context}
    {measurable : MeasurableMap source environment.space encode}
    {program : Ch.Syntax.Core.Code context grade ty}
    (reading : FirstOrderInterpretation environment result program) :
    Core.Request.Realizes (churchFamily source environment result grade encode measurable) program
      (reading.kernel.precomp encode measurable) :=
  ⟨reading, rfl⟩

/-- A realized kernel is the delivered program's kernel at the encoded input,
under every safe reading of the program. -/
@[trust_claim] theorem churchFamily_realizes_apply {α : Type} {source : Space α}
    {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    {environment : Ch.Carrier.Space.FirstOrderContext context} {result : Ch.Syntax.FirstOrder ty}
    {grade : Ch.Syntax.Type.Grade} {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base context}
    {measurable : MeasurableMap source environment.space encode}
    {program : Ch.Syntax.Core.Code context grade ty} {kernel : Kernel source result.space}
    (realizes : Core.Request.Realizes
      (churchFamily source environment result grade encode measurable) program kernel)
    (reading : FirstOrderInterpretation environment result program) (input : α) :
    kernel input = reading.kernel (encode input) := by
  obtain ⟨chosen, law⟩ := realizes
  rw [← law, Kernel.precomp_apply]

end RePPL.Inference.Exact.Church
