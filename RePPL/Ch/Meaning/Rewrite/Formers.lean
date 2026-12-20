module

public import RePPL.Ch.Meaning.Rewrite
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Refinement through value formers

A rewrite that refines a child refines the value built from it: a suspension,
an abstraction, an application, a tabulation, a pair, and a conditional or case
split on a value. Each child is refined on the region the former's own
derivation gives it (the region itself, the region beside the bound variable,
or a case region), and the rewritten former is safe there with the same
meaning. With the code congruences in `Rewrite` and `Rewrite.Closure`, a rewrite
reaches a code under any value that holds it.
-/

namespace RePPL.Ch.Meaning.Rewrite

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type

variable {context : Ctx}

/-- A suspension refines with the code it suspends. -/
@[trust_claim] theorem thunk_congr_lawRefines {grade : Grade} {result : Ty}
    {body rewritten : Phrase context (.code grade result)} (refines : LawRefines body rewritten) :
    LawRefines (Phrase.thunk body) (Phrase.thunk rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.thunk_body
  refine ⟨Safe.thunk rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.thunkOn_apply rewritten _ rewrittenSafe point,
    Safe.thunkOn_apply body safe safe.thunk_body point, same]

/-- An abstraction refines with its body, beside the bound variable. -/
@[trust_claim] theorem lam_congr_lawRefines {argument result : Ty}
    {body rewritten : Phrase (argument :: context) (.val result)}
    (refines : LawRefines body rewritten) :
    LawRefines (Phrase.lam body) (Phrase.lam rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines _ safe.lam_body
  refine ⟨Safe.lamOn rewrittenSafe, Hom.ext fun point => Hom.ext fun value => ?_⟩
  rw [Safe.lamOn_apply rewritten _ rewrittenSafe point value,
    Safe.lamOn_apply body safe safe.lam_body point value, same]

/-- An application refines with its function and its argument. -/
@[trust_claim] theorem app_congr_lawRefines {argument result : Ty}
    {function newFunction : Phrase context (.val (.arrow argument result))}
    {value newValue : Phrase context (.val argument)}
    (functions : LawRefines function newFunction) (values : LawRefines value newValue) :
    LawRefines (Phrase.app function value) (Phrase.app newFunction newValue) := by
  intro region safe
  obtain ⟨functionSafe, functionSame⟩ := functions region safe.app_function
  obtain ⟨valueSafe, valueSame⟩ := values region safe.app_argument
  refine ⟨Safe.app functionSafe valueSafe, Hom.ext fun point => ?_⟩
  rw [Safe.appOn_apply newFunction newValue _ functionSafe valueSafe point,
    Safe.appOn_apply function value safe safe.app_function safe.app_argument point,
    functionSame, valueSame]

/-- A tabulation refines with its body, at every index. -/
@[trust_claim] theorem tabulate_congr_lawRefines {shape : Shape} {element : Ty}
    {body rewritten : Phrase (.index shape :: context) (.val element)}
    (refines : LawRefines body rewritten) :
    LawRefines (Phrase.tabulate body) (Phrase.tabulate rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines _ safe.tabulate_body
  refine ⟨Safe.tabulateOn rewrittenSafe, Hom.ext fun point => Hom.ext fun index => ?_⟩
  rw [Safe.tabulateOn_apply rewritten _ rewrittenSafe point index,
    Safe.tabulateOn_apply body safe safe.tabulate_body point index, same]

/-- A pair refines with its components. -/
@[trust_claim] theorem pair_congr_lawRefines {left right : Ty}
    {first newFirst : Phrase context (.val left)} {second newSecond : Phrase context (.val right)}
    (firsts : LawRefines first newFirst) (seconds : LawRefines second newSecond) :
    LawRefines (Phrase.pair first second) (Phrase.pair newFirst newSecond) := by
  intro region safe
  obtain ⟨firstSafe, firstSame⟩ := firsts region safe.pair_first
  obtain ⟨secondSafe, secondSame⟩ := seconds region safe.pair_second
  refine ⟨Safe.pair firstSafe secondSafe, Hom.ext fun point => ?_⟩
  rw [Safe.pairOn_apply newFirst newSecond _ firstSafe secondSafe point,
    Safe.pairOn_apply first second safe safe.pair_first safe.pair_second point,
    firstSame, secondSame]

/-- A conditional value refines with its branches, each on the environments
where its side of the condition holds. -/
@[trust_claim] theorem ite_congr_lawRefines {result : Ty} (condition : Phrase context (.val .bool))
    {first newFirst second newSecond : Phrase context (.val result)}
    (firsts : LawRefines first newFirst) (seconds : LawRefines second newSecond) :
    LawRefines (Phrase.ite condition first second) (Phrase.ite condition newFirst newSecond) := by
  intro region safe
  obtain ⟨firstSafe, firstSame⟩ := firsts _ safe.ite_first
  obtain ⟨secondSafe, secondSame⟩ := seconds _ safe.ite_second
  refine ⟨Safe.iteOn safe.ite_condition firstSafe secondSafe, Hom.ext fun point => ?_⟩
  rw [Safe.iteOn_apply condition newFirst newSecond _ safe.ite_condition firstSafe secondSafe point,
    Safe.iteOn_apply condition first second safe safe.ite_condition safe.ite_first safe.ite_second
      point, firstSame, secondSame]

/-- A case split on a value refines with its branches, each on the
environments where its side holds. -/
@[trust_claim] theorem valueSumCases_congr_lawRefines {left right result : Ty}
    (scrutinee : Phrase context (.val (.sum left right)))
    {first newFirst : Phrase (left :: context) (.val result)}
    {second newSecond : Phrase (right :: context) (.val result)}
    (firsts : LawRefines first newFirst) (seconds : LawRefines second newSecond) :
    LawRefines (Phrase.valueSumCases scrutinee first second)
      (Phrase.valueSumCases scrutinee newFirst newSecond) := by
  intro region safe
  obtain ⟨firstSafe, firstSame⟩ := firsts _ safe.valueSumCases_first
  obtain ⟨secondSafe, secondSame⟩ := seconds _ safe.valueSumCases_second
  refine ⟨Safe.valueSumCasesOn safe.valueSumCases_scrutinee firstSafe secondSafe,
    Hom.ext fun point => ?_⟩
  rw [Safe.valueSumCasesOn_apply scrutinee newFirst newSecond _ safe.valueSumCases_scrutinee
      firstSafe secondSafe point,
    Safe.valueSumCasesOn_apply scrutinee first second safe safe.valueSumCases_scrutinee
      safe.valueSumCases_first safe.valueSumCases_second point, firstSame, secondSame]

end RePPL.Ch.Meaning.Rewrite
