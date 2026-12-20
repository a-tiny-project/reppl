module

public import RePPL.Api
public import RePPL.Inference.Core.Law
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types
open Law

variable {Γ : Ctx} {g : Grade} {A : Ty} {source : Code Γ g A}

/-- A replacement program of the same context, grade and result type as
`source`. The proof `refines` gives the same law wherever `source` is safe.
We can inspect `step.program` before choosing an inference request. -/
@[api extending] abbrev ProgramRewrite (source : Code Γ g A) :=
  {program // Rewrite.LawRefines source program}

namespace ProgramRewrite

abbrev program (step : ProgramRewrite source) : Code Γ g A :=
  step.val

theorem refines (step : ProgramRewrite source) : Rewrite.LawRefines source step.program :=
  step.property

@[safe_rule] theorem program_safe (step : ProgramRewrite source) {region : Safe.Region Γ}
    (safe : Safe source region) : Safe step.program region :=
  (step.refines region safe).elim fun safe _ => safe

/-- Keep this program unchanged, for example on one side of a bind. -/
@[api extending, reducible, macro_inline] def identity (source : Code Γ g A) : ProgramRewrite source :=
  ⟨source, .refl source⟩

/-- Compose two rewrites in execution order. The second takes the program
produced by the first, as in `orderReads.andThen (memoOnDemand _)`. -/
@[api extending, reducible, macro_inline] def andThen (first : ProgramRewrite source)
    (next : ProgramRewrite first.program) : ProgramRewrite source :=
  ⟨next.program, first.refines.trans next.refines⟩

/-- Rewrite both parts of a bind independently. The continuation's context
includes the result of the first program, so it can use that result. -/
@[api extending, reducible, macro_inline] def bind {h : Grade} {B : Ty} {body : Code (A :: Γ) h B}
    (first : ProgramRewrite source) (next : ProgramRewrite body) :
    ProgramRewrite (Code.bind source body) :=
  ⟨Code.bind first.program next.program,
    (Rewrite.bind_source_lawRefines body first.refines).trans
      (Rewrite.bind_congr_lawRefines first.program next.refines)⟩

/-- Carry an answer for `step.program` back to the safe source, preserving
the exhibit. In a request, `derive using step` asks inference to establish
safety and construct the answer for the replacement program. -/
@[api extending, macro_inline] def answer (step : ProgramRewrite source)
    {request : Request (LawFamily (environment Γ) (space A))}
    (safe : Safe source Probability.Measure.Set.univ)
    (answer : LawAnswer request step.program) : LawAnswer request source :=
  Answer.ofLawRefines step.refines safe answer

end ProgramRewrite

end RePPL.Inference.Core
