import RePPL.Ag.Answer
import RePPL.Ch.HigherOrder.Laws
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag

open Problib Problib.QuasiBorel

/-- Quasi-Borel spaces over the real random source. -/
abbrev QSpace := QuasiBorel.Space SFinite.realSource

/-- A parameterized law retains joint quasi-Borel measurability. -/
abbrev LawFamily (X Y : QSpace) := Hom X (SFinite.object Y)

/-- The law meaning of a Church source, read at the common s-finite grade.
The source retains its grade and has a denotation only when it is interpretable.
An encoded family asks about precomposition by pulling its request back. -/
@[implicit_reducible, trust_claim] noncomputable def churchLawSubject (Γ : Ch.Ctx) (g : Ch.Grade) (τ : Ch.Ty) :
    Subject (LawFamily (Ch.HigherOrder.environment Γ) (Ch.HigherOrder.space τ)) where
  Source := Ch.Code Γ g τ
  denotes program law := ∃ h : Ch.HigherOrder.Interpretable program,
    law = Hom.comp (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ))
      (Ch.HigherOrder.interpret program h)
  functional := fun ⟨_, left⟩ ⟨_, right⟩ => left.trans right.symm

@[trust_claim] theorem sem_churchLaw_iff {Γ : Ch.Ctx} {g : Ch.Grade} {τ : Ch.Ty}
    (p : Ch.Code Γ g τ)
    (μ : LawFamily (Ch.HigherOrder.environment Γ) (Ch.HigherOrder.space τ)) :
    Sem (churchLawSubject Γ g τ) p μ ↔
      ∃ h : Ch.HigherOrder.Interpretable p,
        μ = Hom.comp (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ))
          (Ch.HigherOrder.interpret p h) :=
  Iff.rfl

/-- An interpretation denotes the exact program under the law subject. -/
@[trust_claim] theorem lawDenotation {Γ : Ch.Ctx} {g : Ch.Grade} {τ : Ch.Ty}
    (p : Ch.Code Γ g τ) (h : Ch.HigherOrder.Interpretable p) :
    Sem (churchLawSubject Γ g τ) p
      (Hom.comp (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ))
        (Ch.HigherOrder.interpret p h)) :=
  ⟨h, rfl⟩

/-- Lifting a probability program keeps its law: the lifted program denotes
the law its body denotes. -/
@[trust_claim] theorem lawDenotation_lift {Γ : Ch.Ctx} {τ : Ch.Ty} {p : Ch.Code Γ .prob τ}
    {law : LawFamily (Ch.HigherOrder.environment Γ) (Ch.HigherOrder.space τ)}
    (denotes : Sem (churchLawSubject Γ .prob τ) p law) :
    Sem (churchLawSubject Γ .sfin τ) (Ch.Phrase.lift p) law := by
  obtain ⟨h, rfl⟩ := denotes
  exact ⟨h, Hom.ext fun _ => rfl⟩

end RePPL.Ag
