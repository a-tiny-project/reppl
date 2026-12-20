module

public import RePPL.Ch.Meaning.Rewrite
import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite.Global

open Probability Probability.QuasiBorel

theorem _root_.RePPL.Ch.Meaning.Rewrite.LawRefines.of_everywhere {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {program rewritten : Syntax.Core.Phrase context judgment}
    (programSafe : Safe program Measure.Set.univ) (rewrittenSafe : Safe rewritten Measure.Set.univ)
    (same : Safe.Meaning.meaning rewritten rewrittenSafe =
      Safe.Meaning.meaning program programSafe) : LawRefines program rewritten := by
  intro region safe
  refine ⟨Safe.of_univ rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning rewritten rewrittenSafe,
    Safe.Meaning.meaningOn_eq_meaning program programSafe, same]

end RePPL.Ch.Meaning.Rewrite.Global

namespace RePPL.Ch.Meaning.Rewrite.Global
open Probability Probability.QuasiBorel
theorem regroup_sfin_lawRefines {context : Syntax.Core.Ctx} {first middle result : Syntax.Type.Ty}
    (program : Syntax.Core.Code context .sfin first)
    (next : Syntax.Core.Code (first :: context) .sfin middle)
    (rest : Syntax.Core.Code (middle :: context) .sfin result)
    (programSafe : Safe program Measure.Set.univ) (nextSafe : Safe next Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) :
    LawRefines
      (.bind program
        (.bind next
          (rest.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)))))
      (.bind (.bind program next) rest) := by
  exact LawRefines.of_everywhere
    (Safe.bind programSafe (Safe.bind nextSafe (Safe.rename rest _ restSafe)))
    (Safe.bind (Safe.bind programSafe nextSafe) restSafe)
    (Safe.Equations.bind_assoc program next rest _ programSafe nextSafe restSafe)

theorem bind_lift_return_lawRefines {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (program : Syntax.Core.Code context .sfin result)
    (programSafe : Safe program Measure.Set.univ) :
    LawRefines
      (Syntax.Core.Phrase.bind program
        (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var
          (Syntax.Core.Var.head : Syntax.Core.Var (result :: context) result)))))
      program := by
  have bindSafe := Safe.bind programSafe
    (Safe.lift (Safe.ret (Safe.var (Syntax.Core.Var.head : Syntax.Core.Var (result :: context) result))))
  exact LawRefines.of_everywhere bindSafe programSafe
    (Safe.Equations.bind_lift_return program bindSafe programSafe).symm

end RePPL.Ch.Meaning.Rewrite.Global
