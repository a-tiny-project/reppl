module

import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Core.Law
public import RePPL.Ch.Meaning.Rewrite
meta import Trust.Claim

@[expose] public section

/-! # Force decomposition cell (`Force-R`)

Forcing a suspended computation `Phrase.force (Phrase.thunk body)` refines to
`body` (`force_thunk_lawRefines`), with equivalent safety everywhere. This cell
transports any law request from `body` to `force (thunk body)`, keeping the
exhibit unchanged. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.Force

open RePPL.Inference

/-- Force-R: any law answer for `body` answers the same request for
`Phrase.force (Phrase.thunk body)`, keeping the exhibit unchanged. -/
@[macro_inline, trust_claim] def forceThunk {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    {request : Core.Request
      (Core.Law.LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {body : Ch.Syntax.Core.Code Γ g τ}
    (answer : Core.Law.LawAnswer request body) :
    Core.Law.LawAnswer request (Ch.Syntax.Core.Phrase.force (Ch.Syntax.Core.Phrase.thunk body)) :=
  answer.ofDenotation fun _ denotes => by
    obtain ⟨safe, eq⟩ := denotes
    exact Core.Law.sem_churchLaw_of_lawRefines
      (Ch.Meaning.Rewrite.force_thunk_lawRefines body)
      (Ch.Meaning.Safe.force (Ch.Meaning.Safe.thunk safe))
      ⟨safe, eq⟩

/-- `forceThunk` preserves the answer's exhibit identically. -/
@[trust_claim] theorem forceThunk_exhibit {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    {request : Core.Request
      (Core.Law.LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {body : Ch.Syntax.Core.Code Γ g τ}
    (answer : Core.Law.LawAnswer request body) :
    (forceThunk answer).exhibit = answer.exhibit :=
  rfl

attribute [decompose force any] forceThunk

end RePPL.Inference.Weighted.Cells.Force
