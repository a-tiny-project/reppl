module

public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Loop

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Δ : Ctx} {A B : Ty} {g h : Grade}

theorem factors_raiseRight : {g : Grade} → (h : Grade) → (M : Code Γ g A) →
    Factors (raiseRight h M) M (Hom.identity _)
  | .prob, .prob, _ => fun _ _ _ => rfl
  | .prob, .sfin, M => factors_lift M
  | .sfin, _, _ => fun _ _ _ => rfl

theorem factors_raiseLeft : (h : Grade) → {g : Grade} → (M : Code Γ g A) →
    Factors (raiseLeft h M) M (Hom.identity _)
  | .prob, _, _ => fun _ _ _ => rfl
  | .sfin, .prob, M => factors_lift M
  | .sfin, .sfin, _ => fun _ _ _ => rfl

theorem safe_raiseRight : {g : Grade} → (h : Grade) → {M : Code Γ g A} →
    Safe M Measure.Set.univ → Safe (raiseRight h M) Measure.Set.univ
  | .prob, .prob, _, safe => safe
  | .prob, .sfin, _, safe => Safe.lift safe
  | .sfin, _, _, safe => safe

theorem safe_raiseLeft : (h : Grade) → {g : Grade} → {M : Code Γ g A} →
    Safe M Measure.Set.univ → Safe (raiseLeft h M) Measure.Set.univ
  | .prob, _, _, safe => safe
  | .sfin, .prob, _, safe => Safe.lift safe
  | .sfin, .sfin, _, safe => safe

theorem J.foldM {E S S' : Ty} {h₀ h₁ : Grade} {b : Frame Δ Γ} {initial : Code Γ g S}
    {step : Code (E :: S :: Γ) g S} {rows : Val Γ (.list E)} {initial' : Code Δ h₀ S'}
    {step' : Code (E :: S' :: Δ) h₁ S'} {rows' : Val Δ (.list E)}
    {invariant : Frame (S' :: Δ) (S :: Γ)}
    (start : J .refl .refl b initial initial' invariant)
    (each : J (.cons (.cons .refl)) (.cons (.cons .refl)) (invariant.pass E) step step' invariant)
    (reads : b.translate rows = some rows') (rowsSafe : Safe rows Measure.Set.univ)
    (rowsSafe' : Safe rows' Measure.Set.univ) :
    J .refl .refl b (Code.foldM initial step rows)
      (Code.foldM (raiseRight h₁ initial') (raiseLeft h₀ step') rows') invariant := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨invariantSafe, start⟩ := start.holds safe
  have passed := invariant.pass_defined E invariantSafe
  obtain ⟨_, each⟩ := each.holds passed
  refine ⟨invariantSafe, ?_⟩
  have entry : ((invariant.pass E).drawn passed).entry = ((invariant.drawn invariantSafe).pass E).entry :=
    Hom.ext fun point => invariant.pass_entry E invariantSafe passed point
  rw [entry] at each
  have start' : Marg (fun _ => True) (b.drawn safe).entry initial (Hom.identity _)
      (raiseRight h₁ initial') (invariant.drawn invariantSafe).entry fun _ => True :=
    Marg.residual_congr start (safe_raiseRight h₁ start.residualSafe) (factors_raiseRight h₁ initial')
  have each' : Marg (fun _ => True) ((invariant.drawn invariantSafe).pass E).entry step dropRow
      (raiseLeft h₀ step') (Hom.comp (invariant.drawn invariantSafe).entry dropRow) fun _ => True :=
    Marg.residual_congr each (safe_raiseLeft h₀ each.residualSafe) (factors_raiseLeft h₀ step')
  exact Marg.loop rowsSafe rowsSafe' start' each'
    (Drawn.shares (b.drawn safe) _ _ fun point _ latent =>
      b.meaning_translate reads safe rowsSafe rowsSafe' latent point)
    fun _ _ => trivial

end RePPL.Inference.Marginal.Frame.Loop
