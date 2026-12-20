module

public import RePPL.Inference.Core.Law
public import RePPL.Ch.Meaning.Rewrite.Spine
public import RePPL.Ch.Defun.Compile
public import RePPL.Ch.Defun.Law
meta import Trust.Claim

@[expose] public section

/-! Defunctionalization on the gradient's route.

Reverse mode differentiates first-order programs. A program whose closures
escape reaches it through defunctionalization (`RePPL.Ch.Defun`): a plan of
closure records, a first-order program, and a `Translates` derivation that
certifies it. `Defun.lawRefines` gives the first-order program the source's
law on every region where the source is safe, so an answer about the
first-order program answers a source safe everywhere with the same exhibit
and target (`Answer.ofTranslates`). The request reads the source's denotation, and the
exhibit runs the first-order program.

Rematerialization runs before the translation. A let whose returned value has
a type with no closure, is small, and reads only the program context, as
`w := θ·θ` does, is substituted into its continuation, so no record holds the
value. A closure that captured only such lets becomes a bare tag. Each
substitution is `ret_bind_lawRefines` at the value's head projection
(`project_lawRefines`), placed beneath the binds the pass keeps by
`bind_congr_lawRefines`, so the pass keeps the law on every region where
the program is safe (`rematerialize_lawRefines`). It composes with the
translation's law by `LawRefines.trans` (`Answer.ofRematerialized`). The
pass walks only the program's spine, the
continuations of its binds, so it never walks a substituted value, and it ends
within the program's size.

The compiler checks a plan (`Defun.planOf`) and names a refusal
(`Defun.refusalOf`, `Defun.Refusal.message`). It does not yet emit the
first-order program or its derivation, so the caller supplies both.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Defun

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Rewrite RePPL.Ch.Meaning RePPL.Ch.Meaning.Rewrite.Spine RePPL.Ch.Defun RePPL.Ch.Defun.Translate RePPL.Ch.Defun.Compile RePPL.Ch.Defun.Records RePPL.Ch.Defun.Law

/-! ### Rematerialization -/

/-- The size up to which a let's returned value is substituted into the let's
continuation. -/
def rematerializeBudget : Nat := 16

/-- Whether a let's returned value is substituted: its type holds no closure,
its size is within `rematerializeBudget`, and it reads only the program
context, which lies beneath `depth` locals. -/
def rematerializes {context : Ctx} {first : Ty} (depth : Nat) (value : Val context first) : Bool :=
  closureFree first &&
    decide (value.size ≤ rematerializeBudget) &&
    (freeAbove value 0).all fun position => depth ≤ position

/-- Rematerialize the lets on a program's spine beneath `depth` locals, within
`fuel` binds. A let whose returned value rematerializes is substituted into its
continuation. Every other bind keeps its source, and its continuation is
rematerialized beneath one more local. -/
def rematerializeAt :
    {context : Ctx} →
      {grade : Grade} →
      {result : Ty} →
      Nat →
      Nat →
      Code context grade result →
      Code context grade result
  | _, _, _, depth, fuel + 1, .bind source body =>
      match source with
      | .ret value =>
          if rematerializes depth value then
            rematerializeAt depth fuel (body.instantiate value.project)
          else .bind (.ret value) (rematerializeAt (depth + 1) fuel body)
      | source => .bind source (rematerializeAt (depth + 1) fuel body)
  | _, _, _, _, _, program => program

/-- Rematerialize a program's lets. Each step removes a bind from the spine or
passes one, so the program's size bounds the steps. -/
def rematerialize {context : Ctx} {grade : Grade} {result : Ty}
    (program : Code context grade result) : Code context grade result :=
  rematerializeAt 0 program.size program

/-- Rematerialization keeps the law on every region where the program is
safe. Each substitution is `ret_bind_lawRefines` at the value's head
projection, and each kept bind is `bind_congr_lawRefines`. -/
@[trust_claim] theorem rematerializeAt_lawRefines {context : Ctx} {grade : Grade} {result : Ty}
    (depth fuel : Nat) (program : Code context grade result) :
    LawRefines program (rematerializeAt depth fuel program) := by
  induction fuel generalizing context grade depth program with
  | zero => exact LawRefines.refl program
  | succ fuel rest =>
      cases program
      case bind source body =>
        cases source
        case ret value =>
          show LawRefines _ (if rematerializes depth value then _ else _)
          split
          · exact ((ret_bind_lawRefines (project_lawRefines value) body).trans
              (LawRefines.of_eq (Phrase.subst_congr body _ _ fun boundVar => by
                cases boundVar <;> rfl))).trans (rest depth _)
          · exact bind_congr_lawRefines _ (rest (depth + 1) body)
        all_goals exact bind_congr_lawRefines _ (rest (depth + 1) body)
      all_goals exact LawRefines.refl _

/-- A program has the law of its rematerialization on every region where it is
safe. -/
@[trust_claim] theorem rematerialize_lawRefines {context : Ctx} {grade : Grade} {result : Ty}
    (program : Code context grade result) : LawRefines program (rematerialize program) :=
  rematerializeAt_lawRefines 0 program.size program

end RePPL.Inference.ADEV.Defun

namespace RePPL.Inference

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Rewrite RePPL.Ch.Meaning RePPL.Ch.Meaning.Rewrite.Spine RePPL.Ch.Defun RePPL.Ch.Defun.Translate RePPL.Ch.Defun.Compile RePPL.Ch.Defun.Records RePPL.Ch.Defun.Law
open ADEV.Defun (rematerialize rematerialize_lawRefines)

/-! ### Answers through the translation -/

variable {Γ : Ctx} {grade : Grade} {result : Ty} {records : Records} {sites : Sites Γ records}
  {request : Core.Request
    (Core.Law.LawFamily (Space.Types.environment Γ) (Space.Types.space result))}

/-- An answer about a translation answers its source, with the translation's
exhibit and target, where the source is safe everywhere. -/
@[macro_inline, trust_claim] def Core.Answer.ofTranslates (free : closureFree result = true)
    {program : Code Γ grade result} {target : Code (records.ctx Γ) grade (records.ty result)}
    (translates : Translates records sites (Δ := []) program target)
    (safe : Safe program Probability.Measure.Set.univ)
    (answer : RePPL.Inference.Core.Law.LawAnswer request
      (castCode (records.ctx_of_closureFree Γ sites.globals)
        (translate_of_closureFree records.record free) target)) :
    RePPL.Inference.Core.Law.LawAnswer request program :=
  Core.Answer.ofLawRefines (lawRefines free translates) safe answer

/-- An answer about the translation of a program's rematerialization answers
the program, with the translation's exhibit and target, where the
program is safe everywhere. -/
@[macro_inline, trust_claim] def Core.Answer.ofRematerialized (free : closureFree result = true)
    {program : Code Γ grade result} {target : Code (records.ctx Γ) grade (records.ty result)}
    (translates : Translates records sites (Δ := []) (rematerialize program) target)
    (safe : Safe program Probability.Measure.Set.univ)
    (answer : RePPL.Inference.Core.Law.LawAnswer request
      (castCode (records.ctx_of_closureFree Γ sites.globals)
        (translate_of_closureFree records.record free) target)) :
    RePPL.Inference.Core.Law.LawAnswer request program :=
  Core.Answer.ofLawRefines ((rematerialize_lawRefines program).trans (lawRefines free translates))
    safe answer

end RePPL.Inference
