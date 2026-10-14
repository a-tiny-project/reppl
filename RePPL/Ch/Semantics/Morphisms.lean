import RePPL.Ch.Semantics.Interpretation
import RePPL.Ch.Semantics.Giry
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics.Interpretation

open Problib.Measure

/-- An interpreted probability source yields a QBS morphism into its Giry law space. -/
@[trust_claim] noncomputable def probabilityValue {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source) :
    Problib.QuasiBorel.Hom
      (Problib.QuasiBorel.Space.ofMeasurable Real.borel environment.space)
      (Problib.QuasiBorel.Space.ofMeasurable Real.borel (Giry.space result.space)) :=
  giryKernelValue interpretation.meaning.kernel interpretation.probability

/-- The QBS value retains the exact law assigned to the typed Church source. -/
@[trust_claim] theorem probabilityValue_measure {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source)
    (input : Env base context) :
    (interpretation.probabilityValue input).val = interpretation.meaning.kernel input := rfl

/-- Equal source interpretations give the same QBS law-valued morphism. -/
@[trust_claim] theorem probabilityValue_unique {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (left right : Interpretation environment result source) :
    left.probabilityValue = right.probabilityValue := by
  apply Problib.QuasiBorel.Hom.ext
  intro input
  apply Subtype.ext
  exact congrArg (fun kernel => kernel input) (left.unique right)

end RePPL.Ch.Semantics.Interpretation
