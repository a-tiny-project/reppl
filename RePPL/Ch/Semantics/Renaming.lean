import RePPL.Ch.Semantics.Substitution
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure

/-! ### Renaming

A renaming is the substitution whose images are variables. A first-order
variable is pure and measurable, so every renaming between first-order
contexts is a measurable substitution, and a renamed program's derivation is
its substituted derivation.
-/

/-- A renaming between first-order contexts is a measurable substitution: each
image is a variable, pure at its first-order carrier and read by a coordinate
projection. -/
theorem MeasurableSubstitution.ofRenaming {source target : Ctx}
    (sourceEnvironment : FirstOrderContext source) (targetEnvironment : FirstOrderContext target)
    (contextMap : Renaming source target) :
    MeasurableSubstitution sourceEnvironment targetEnvironment
      (RePPL.Ch.Substitution.ofRenaming contextMap) where
  pure boundVar := (sourceEnvironment.lookup boundVar).total
  measurable boundVar := ValueMeasurable.var targetEnvironment (contextMap boundVar)

/-- Read a meaning through the exact environment map induced by typed renaming. -/
@[trust_claim] noncomputable def Meaning.rename {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    (meaning : Meaning sourceEnvironment result grade)
    (targetEnvironment : FirstOrderContext target) (contextMap : Renaming source target) :
    Meaning targetEnvironment result grade :=
  meaning.subst targetEnvironment (RePPL.Ch.Substitution.ofRenaming contextMap)
    (MeasurableSubstitution.ofRenaming sourceEnvironment targetEnvironment contextMap)

/-- Every accepted source derivation transports through typed variable renaming. -/
@[trust_claim] theorem Derivation.rename {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {code : Code source grade ty} {meaning : Meaning sourceEnvironment result grade}
    (derivation : Derivation code meaning) (targetEnvironment : FirstOrderContext target)
    (contextMap : Renaming source target) :
    Derivation (code.rename contextMap) (meaning.rename targetEnvironment contextMap) :=
  Phrase.subst_ofRenaming code contextMap ▸
    derivation.subst targetEnvironment (RePPL.Ch.Substitution.ofRenaming contextMap)
      (MeasurableSubstitution.ofRenaming sourceEnvironment targetEnvironment contextMap)

/-- Reuse a certified program under new binders without changing its captured law. -/
@[trust_claim] noncomputable def Interpretation.rename {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {code : Code source grade ty} (interpretation : Interpretation sourceEnvironment result code)
    (targetEnvironment : FirstOrderContext target) (contextMap : Renaming source target) :
    Interpretation targetEnvironment result (code.rename contextMap) :=
  ⟨interpretation.meaning.rename targetEnvironment contextMap,
    interpretation.derivation.rename targetEnvironment contextMap⟩

/-- The renamed source reads precisely the environment selected by its context map. -/
@[trust_claim] theorem Interpretation.rename_apply {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {code : Code source grade ty} (interpretation : Interpretation sourceEnvironment result code)
    (targetEnvironment : FirstOrderContext target) (contextMap : Renaming source target)
    (input : Env base target) :
    (interpretation.rename targetEnvironment contextMap).meaning.kernel input =
      interpretation.meaning.kernel (contextMap.eval base input) := rfl

end RePPL.Ch.Semantics
