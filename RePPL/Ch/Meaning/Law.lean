module

public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Rules

@[expose] public section

set_option autoImplicit false

/-! # S-finite laws of λCh computations

`law M safe` embeds a safe computation's meaning into the s-finite monad.
This module collects the base law equations for return, bind, rename, score,
and probability mass normalization. -/

namespace RePPL.Ch.Meaning.Law

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

variable {Γ : Ctx} {A C : Ty} {g : Grade}

/-- A computation's law at an environment, read as s-finite. -/
noncomputable def law (M : Code Γ g A) (safe : Safe M Measure.Set.univ) :
    Hom (environment Γ) (SFinite.object (space A)) :=
  Hom.comp (Space.Monad.Laws.embed g (space A)) (Safe.Meaning.meaning M safe)

/-- A probability computation's law has mass one. -/
theorem law_mass (M : Code Γ .prob A) (safe : Safe M Measure.Set.univ)
    (point : (environment Γ).Carrier) :
    SFinite.mass (space A) (law M safe point) = Real.ENNReal.one :=
  SFinite.ofProbability_univ _

theorem law_lift (M : Code Γ .prob A) (safe : Safe M Measure.Set.univ) :
    law (.lift M) (Safe.lift safe) = law M safe := by
  refine Hom.ext fun point => ?_
  change Safe.Meaning.meaning (.lift M) _ point =
    SFinite.ofProbability (Safe.Meaning.meaning M safe point)
  rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
  exact Safe.lift_apply M _ _

/-- A sequence's law: the first part's law, then the continuation's beside it. -/
theorem law_bind {g' : Grade} (M : Code Γ g A) (N : Code (A :: Γ) g' C)
    (safe : Safe (Phrase.bind M N) Measure.Set.univ) (firstSafe : Safe M Measure.Set.univ)
    (secondSafe : Safe N Measure.Set.univ) (input : (environment Γ).Carrier) :
    law (Phrase.bind M N) safe input =
      SFinite.bind (law M firstSafe input)
        (Hom.comp (law N secondSafe)
          (Space.pair (Hom.identity (space A)) (Hom.constant (space A) (environment Γ) input))) :=
  Safe.Meaning.bind_embed_everywhere M N safe firstSafe secondSafe input

theorem law_ret (value : Val Γ A) (safe : Safe (Phrase.ret value) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (input : (environment Γ).Carrier) :
    law (Phrase.ret value) safe input =
      SFinite.pure (space A) (Safe.Meaning.meaning value valueSafe input) :=
  (congrArg (Space.Monad.Laws.embed .prob (space A))
    (Safe.Rules.ret_everywhere_of value safe valueSafe input)).trans
    (Space.Laws.embed_unit .prob _)

/-- A renamed computation's law is the computation's at the renamed environment. -/
theorem law_rename {Γ₁ Γ₂ : Ctx} (N₀ : Code Γ₁ g C) (rename : Ch.Syntax.Binding.Renaming Γ₁ Γ₂)
    (originalSafe : Safe N₀ Measure.Set.univ) (safe : Safe (N₀.rename rename) Measure.Set.univ)
    (point : (environment Γ₂).Carrier) :
    law (N₀.rename rename) safe point =
      law N₀ originalSafe (Space.Renaming.renameEnvironment rename point) := by
  show Space.Monad.Laws.embed g (space C) (Safe.Meaning.meaning (N₀.rename rename) safe point) =
    Space.Monad.Laws.embed g (space C)
      (Safe.Meaning.meaning N₀ originalSafe (Space.Renaming.renameEnvironment rename point))
  rw [show Safe.Meaning.meaning (N₀.rename rename) safe =
      Hom.comp (Safe.Meaning.meaning N₀ originalSafe) (Space.Renaming.renameEnvironment rename) from
    Safe.Meaning.rename N₀ originalSafe rename]
  rfl

/-- A score's law: the weight times the point mass at the unit. -/
theorem law_score {context : Ctx} (weight : Val context (.real .nonneg))
    (safe : Safe (Phrase.score weight) Measure.Set.univ) (weightSafe : Safe weight Measure.Set.univ)
    (input : (environment context).Carrier) :
    law (Phrase.score weight) safe input =
      SFinite.scale (space .unit) (Real.ENNReal.finite (Safe.Meaning.meaning weight weightSafe input),
        SFinite.pure (space .unit) ()) := by
  show Space.Monad.Laws.embed .sfin (space .unit)
      (Safe.Meaning.meaning (Phrase.score weight) safe input) = _
  rw [Ch.Meaning.Safe.Rules.score_apply weight safe weightSafe input,
    Ch.Meaning.Space.Primitive.scoreValue_apply]
  exact SFinite.score_bind (Real.ENNReal.finite (Safe.Meaning.meaning weight weightSafe input))
    (Hom.comp (SFinite.unit _) (Hom.constant _ (space .unit) ()))

end RePPL.Ch.Meaning.Law
