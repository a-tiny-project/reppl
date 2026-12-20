module
public import RePPL.Ch.Meaning.Memo.Translate.Certificate

public import RePPL.Inference.Core.Law
public import RePPL.Inference.Exact.Plan
import RePPL.Inference.Memo.Compile
meta import Trust.Claim

@[expose] public section

/-! Deliveries through the store-passing compilation of `mem`.

`memo_compile` closes `Compiled program out` (`RePPL.Inference.Memo.Compile`), and
`Compiled.lawRefines`, registered there as the law rewrite at `mem`, gives
`out` the program's law wherever the program is safe. A first-order reading of
the program is then delivered by `out` (`Deliverable.ofMemCompiled`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Memo.Translate

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning

variable {Γ : Ctx} {grade : Grade} {result : Ty}

/-- A first-order reading of a program whose memo tables sit on its spine is
delivered by the program's compilation, with the reading's kernel. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Plan.Deliverable.ofMemCompiled
    {environment : Ch.Carrier.Space.FirstOrderContext Γ} {resultType : Ch.Syntax.FirstOrder result}
    {program compiled : Code Γ grade result}
    (compiles : Memo.Translate.Compiled program compiled)
    (source : Safe.FirstOrder.FirstOrderInterpretation environment resultType program) :
    Exact.Plan.Deliverable environment resultType grade source.kernel where
  program := compiled
  law :=
    (Rewrite.LawRefines.kernel compiles.lawRefines source).elim fun reading same =>
      ⟨reading, Probability.Measure.Kernel.ext same⟩

end RePPL.Inference.Memo.Translate
