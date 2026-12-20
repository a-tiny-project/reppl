module

public import RePPL.Inference.Core.Law
public import RePPL.Inference.Core.Reduction
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Law

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open Answer

variable {Γ : Ctx} {σ τ : Ty} {g h k : Grade}

noncomputable def bindView (q : Code (σ :: Γ) h τ) (hq : Safe q Measure.Set.univ)
    (μ : LawFamily (environment Γ) (space σ)) : LawFamily (environment Γ) (space τ) :=
  SFinite.bindContext μ (Hom.comp (Space.Monad.Laws.embed h (space τ))
    (Hom.comp (meaning q hq) (Space.swap (environment Γ) (space σ))))

@[trust_claim] theorem sem_bind {m : Code Γ g σ} {μ : LawFamily (environment Γ) (space σ)}
    (hm : Sem (churchLawSubject Γ g σ) m μ)
    (q : Code (σ :: Γ) h τ) (hq : Safe q Measure.Set.univ) :
    Sem (churchLawSubject Γ (g.join h) τ) (.bind m q) (bindView q hq μ) := by
  obtain ⟨hs, rfl⟩ := hm
  refine ⟨Safe.bind hs hq, Hom.ext fun x => ?_⟩
  rw [bindView, SFinite.bindContext_apply]
  exact (bind_embed_everywhere m q _ hs hq x).symm

@[trust_claim] theorem lintegral_bindView
    (q : Code (σ :: Γ) h τ) (hq : Safe q Measure.Set.univ)
    (μ : LawFamily (environment Γ) (space σ)) (x : (environment Γ).Carrier)
    {f : (space τ).Carrier → Real.ENNReal} (hf : Measure.ENNRealMeasurable (space τ).toMeasurable f) :
    Measure.lintegral (bindView q hq μ x).val f =
      Measure.lintegral (μ x).val (fun y =>
        Measure.lintegral (Space.Monad.Laws.embed h (space τ) (meaning q hq (y, x))).val f) := by
  rw [bindView, SFinite.bindContext_apply, SFinite.bind_val, Measure.Measure.lintegral_bind _ _ hf]
  rfl

@[trust_claim] theorem bindView_congr {q : Code (σ :: Γ) h τ} {q' : Code (σ :: Γ) k τ}
    {hq : Safe q Measure.Set.univ} {hq' : Safe q' Measure.Set.univ}
    {μ : LawFamily (environment Γ) (space σ)}
    {P : (environment Γ).Carrier → (space σ).Carrier → Prop}
    (support : ∀ x, SFinite.Concentrated (μ x) (P x))
    (agree : ∀ x y, P x y →
      Space.Monad.Laws.embed h (space τ) (meaning q hq (y, x)) =
      Space.Monad.Laws.embed k (space τ) (meaning q' hq' (y, x))) :
    bindView q hq μ = bindView q' hq' μ := by
  apply Hom.ext
  intro x
  rw [bindView, bindView, SFinite.bindContext_apply, SFinite.bindContext_apply]
  exact support x _ _ (agree x)

abbrev QueryModel (m : Code Γ g σ) (q : Code (σ :: Γ) h τ) (hq : Safe q Measure.Set.univ) :=
  LawAnswer (Request.model (churchLawSubject Γ (g.join h) τ)
    (fun μ ν => bindView q hq μ = ν)) m

@[trust_claim] def bindQuery {m : Code Γ g σ} (hm : Safe m Measure.Set.univ)
    (q : Code (σ :: Γ) h τ) (hq : Safe q Measure.Set.univ) : QueryModel m q hq :=
  Answer.model (lawDenotation m hm) (sem_bind (lawDenotation m hm) q hq) rfl

end RePPL.Inference.Core.Law
