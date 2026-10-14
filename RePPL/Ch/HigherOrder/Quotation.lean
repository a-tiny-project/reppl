import RePPL.Ch.HigherOrder.Substitution
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-- A pure return retains its exact Church value and purity evidence.
This is a value interpretation, with no higher-order probability kernel claim. -/
inductive Quoted : {context : Ctx} → {ty : Ty} → (context ⊢ Prob ty) → Type where
  | ret {context : Ctx} {ty : Ty} (value : context ⊢ ty) (supported : Supported value) :
      Quoted (Code.ret value)

namespace Quoted

/-- Recover the source value directly from the indexed code constructor. -/
def value {context : Ctx} {ty : Ty} {code : context ⊢ Prob ty} :
    Quoted code → (context ⊢ ty)
  | .ret value _ => value

/-- The interpretation cannot attach itself to an unrelated source. -/
@[trust_claim] theorem source_exact {context : Ctx} {ty : Ty} {code : context ⊢ Prob ty}
    (quoted : Quoted code) : code = Code.ret quoted.value := by
  cases quoted
  rfl

/-- Interpret the source value stored in the actual return. -/
noncomputable def morphism {context : Ctx} {ty : Ty} {code : context ⊢ Prob ty} :
    Quoted code → QuasiBorel.Hom (environment context) (space ty)
  | .ret value supported => meaning value supported

/-- The code index determines the morphism independently of evidence choice. -/
@[trust_claim] theorem morphism_unique {context : Ctx} {ty : Ty} {code : context ⊢ Prob ty}
    (first second : Quoted code) : first.morphism = second.morphism := by
  cases first
  cases second
  rfl

/-- Church code substitution preserves the source-indexed value evidence. -/
def subst {source target : Ctx} {ty : Ty} {code : source ⊢ Prob ty}
    (quoted : Quoted code) (substitution : RePPL.Ch.Substitution source target)
    (images : SubstitutionSupported substitution) : Quoted (code.subst substitution) :=
  match quoted with
  | .ret value supported => .ret (value.subst substitution) (supported.subst substitution images)

/-- Code substitution with pure images composes the denoted environment. -/
@[trust_claim] theorem morphism_subst {source target : Ctx} {ty : Ty} {code : source ⊢ Prob ty}
    (quoted : Quoted code) (substitution : RePPL.Ch.Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Supported (substitution boundVar)) :
    (quoted.subst substitution (SubstitutionSupported.of_pure images)).morphism =
      QuasiBorel.Hom.comp quoted.morphism (substituteEnvironment substitution images) := by
  cases quoted with
  | ret value supported => exact meaning_subst value supported substitution images

/-- Quoting a beta redex and its hygienic reduct preserves the value morphism. -/
@[trust_claim] theorem beta {context : Ctx} {argument result : Ty}
    (body : (context, argument) ⊢ result) (argumentValue : context ⊢ argument)
    (supported : Supported (Val.app (Val.lam body) argumentValue)) :
    (Quoted.ret (Val.app (Val.lam body) argumentValue) supported).morphism =
      (Quoted.ret (body.instantiate argumentValue)
        (Supported.subst (Pure.right (Pure.right (Pure.left supported))) _
          (SubstitutionSupported.single (Pure.right supported)))).morphism :=
  meaning_beta body argumentValue supported

end Quoted

end RePPL.Ch.HigherOrder
