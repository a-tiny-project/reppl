module
import RePPL.Ch.Syntax.Type.WalkSimp
public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Syntax.Binding.Substitution
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Support

/-- The higher-order interpretation reads `Pure` evidence at every judgment. -/
abbrev Supported {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  Syntax.Core.Pure phrase

namespace Supported

@[trust_claim] theorem rename {source : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase source judgment} (supported : Supported phrase)
    {target : Syntax.Core.Ctx} (contextMap : Syntax.Binding.Renaming source target) :
    Supported (phrase.rename contextMap) :=
  (Syntax.Core.Phrase.admitted_rename phrase contextMap).trans supported

end Supported

/-- A substitution preserves purity at variables. A variable is pure exactly at a
total type, so only those variables must map to pure values. -/
def SubstitutionSupported {source target : Syntax.Core.Ctx}
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target) : Prop :=
  ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
    Syntax.Core.Pure (Syntax.Core.Val.var boundVar) → Syntax.Core.Pure (substitution boundVar)

namespace SubstitutionSupported

/-- Pointwise pure images preserve purity. -/
theorem of_pure {source target : Syntax.Core.Ctx}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution source target}
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Syntax.Core.Pure (substitution boundVar)) : SubstitutionSupported substitution :=
  fun boundVar _ => images boundVar

@[trust_claim] theorem lift {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution source target}
    (supported : SubstitutionSupported substitution) :
    SubstitutionSupported
      (RePPL.Ch.Syntax.Binding.Substitution.lift (bound := bound) substitution) := by
  intro ty boundVar pure
  cases boundVar with
  | head => exact pure
  | tail boundVar =>
      exact Supported.rename (supported boundVar pure) (Syntax.Binding.Renaming.weaken bound)

@[trust_claim] theorem single {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {value : context ⊢ bound} (supported : Supported value) :
    SubstitutionSupported (RePPL.Ch.Syntax.Binding.Substitution.single value) := by
  intro ty boundVar pure
  cases boundVar with
  | head => exact supported
  | tail boundVar => exact pure

end SubstitutionSupported

namespace Supported

@[trust_claim] theorem subst {source : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase source judgment} (supported : Supported phrase)
    {target : Syntax.Core.Ctx} (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (images : SubstitutionSupported substitution) : Supported (phrase.subst substitution) := by
  induction phrase generalizing target with
  | var boundVar => exact images boundVar supported
  | _ =>
      simp_all [Supported, Syntax.Core.Pure, phrase_walk, Syntax.Core.Phrase.admitted,
        SubstitutionSupported.lift]

end Supported

end RePPL.Ch.Meaning.Space.Support
