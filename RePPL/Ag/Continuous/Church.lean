import RePPL.Ag.Continuous
import Problib.Measure.Kernel.Precomp
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure

/-- Deliver an inspectable Church program with its interpretation, using a
measurable encoding of request parameters into the runtime environment. This
certifies source semantics. Lowering, numerical, and native evidence are separate. -/
@[implicit_reducible, trust_claim] def churchFamily {α : Type} (source : Space α) {context : Ch.Ctx} {ty : Ch.Ty}
    (environment : Ch.Semantics.FirstOrderContext context)
    (result : Ch.Semantics.FirstOrder ty) (grade : Ch.Grade)
    (encode : α → Ch.Env Ch.Semantics.base context)
    (measurable : MeasurableMap source environment.space encode) :
    Interface (Kernel source result.space) where
  Exhibit := Ch.Code context grade ty
  realizes program kernel :=
    ∃ interpretation : Ch.Semantics.Interpretation environment result program,
      interpretation.meaning.kernel.precomp encode measurable = kernel

/-- A realized kernel is the delivered program's kernel at the encoded input,
under every interpretation of the program. -/
@[trust_claim] theorem churchFamily_realizes_apply {α : Type} {source : Space α} {context : Ch.Ctx} {ty : Ch.Ty}
    {environment : Ch.Semantics.FirstOrderContext context}
    {result : Ch.Semantics.FirstOrder ty} {grade : Ch.Grade}
    {encode : α → Ch.Env Ch.Semantics.base context}
    {measurable : MeasurableMap source environment.space encode}
    {program : Ch.Code context grade ty} {kernel : Kernel source result.space}
    (realizes : Realizes (churchFamily source environment result grade encode measurable)
      program kernel)
    (interpretation : Ch.Semantics.Interpretation environment result program) (input : α) :
    kernel input = interpretation.meaning.kernel (encode input) := by
  obtain ⟨chosen, law⟩ := realizes
  rw [← law, Kernel.precomp_apply]
  exact congrArg (fun kernel => kernel (encode input)) (chosen.unique interpretation)

end RePPL.Ag.Continuous
