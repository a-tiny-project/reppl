import RePPL.Ch.Substitution
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

/-- The higher-order interpretation reads `Pure` evidence at every judgment. -/
abbrev Supported {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Prop :=
  Pure phrase

namespace Supported

@[trust_claim] theorem rename {source : Ctx} {judgment : Judgment} {phrase : Phrase source judgment}
    (supported : Supported phrase) {target : Ctx} (contextMap : Renaming source target) :
    Supported (phrase.rename contextMap) :=
  (Phrase.admitted_rename phrase contextMap).trans supported

end Supported

/-- A substitution preserves purity at variables. A variable is pure exactly at a
total type, so only those variables must map to pure values. -/
def SubstitutionSupported {source target : Ctx}
    (substitution : RePPL.Ch.Substitution source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), Pure (Val.var boundVar) → Pure (substitution boundVar)

namespace SubstitutionSupported

/-- Pointwise pure images preserve purity. -/
theorem of_pure {source target : Ctx} {substitution : RePPL.Ch.Substitution source target}
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar)) :
    SubstitutionSupported substitution :=
  fun boundVar _ => images boundVar

@[trust_claim] theorem lift {source target : Ctx} {bound : Ty}
    {substitution : RePPL.Ch.Substitution source target}
    (supported : SubstitutionSupported substitution) :
    SubstitutionSupported (RePPL.Ch.Substitution.lift (bound := bound) substitution) := by
  intro ty boundVar pure
  cases boundVar with
  | head => exact pure
  | tail boundVar => exact Supported.rename (supported boundVar pure) (Renaming.weaken bound)

@[trust_claim] theorem single {context : Ctx} {bound : Ty} {value : context ⊢ bound}
    (supported : Supported value) : SubstitutionSupported (RePPL.Ch.Substitution.single value) := by
  intro ty boundVar pure
  cases boundVar with
  | head => exact supported
  | tail boundVar => exact pure

end SubstitutionSupported

namespace Supported

@[trust_claim] theorem subst {source : Ctx} {judgment : Judgment} {phrase : Phrase source judgment}
    (supported : Supported phrase) {target : Ctx}
    (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionSupported substitution) :
    Supported (phrase.subst substitution) := by
  induction phrase generalizing target with
  | var boundVar => exact images boundVar supported
  | _ => simp_all [Supported, Pure, Phrase.subst, Phrase.admitted, SubstitutionSupported.lift]

end Supported

end RePPL.Ch.HigherOrder
