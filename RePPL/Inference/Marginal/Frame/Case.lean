module

public import RePPL.Inference.Marginal.Frame.Loop

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Case

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Loop

variable {Γ Γ₀ Δ Δ₀ : Ctx} {A B C C' : Ty} {g h₁ h₂ : Grade}

theorem J.case {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {v : Val Γ (.sum C C')} {w : Val Δ (.sum C C')}
    {M₁ : Code (C :: Γ) g A} {M₂ : Code (C' :: Γ) g A}
    {R₁ : Code (C :: Δ) h₁ B} {R₂ : Code (C' :: Δ) h₂ B} {b' : Frame (B :: Δ₀) (A :: Γ₀)}
    (reads : b.translate v = some w)
    (first : J (.cons sourceBase) (.cons residualBase) (b.pass C) M₁ R₁ b')
    (second : J (.cons sourceBase) (.cons residualBase) (b.pass C') M₂ R₂ b')
    (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ) :
    J sourceBase residualBase b (Code.sumCases v M₁ M₂)
      (Code.sumCases w (raiseRight h₂ R₁) (raiseLeft h₁ R₂)) b' := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨safe', first⟩ := first.holds (b.pass_defined C safe)
  obtain ⟨_, second⟩ := second.holds (b.pass_defined C' safe)
  refine ⟨safe', ?_⟩
  rw [show ((b.pass C).drawn (b.pass_defined C safe)).entry = ((b.drawn safe).pass C).entry from
    Hom.ext fun point => b.pass_entry C safe _ point] at first
  rw [show ((b.pass C').drawn (b.pass_defined C' safe)).entry = ((b.drawn safe).pass C').entry from
    Hom.ext fun point => b.pass_entry C' safe _ point] at second
  have first' := Marg.residual_congr first (safe_raiseRight h₂ first.residualSafe)
    (factors_raiseRight h₂ R₁)
  have second' := Marg.residual_congr second (safe_raiseLeft h₁ second.residualSafe)
    (factors_raiseLeft h₁ R₂)
  exact Marg.branch (b.drawn safe) vSafe wSafe
    (Marg.strengthen first' (fun _ _ => trivial) fun _ _ _ => trivial)
    (Marg.strengthen second' (fun _ _ => trivial) fun _ _ _ => trivial)
    (Drawn.shares (b.drawn safe) _ _ fun point _ latent =>
      b.meaning_translate reads safe vSafe wSafe latent point)
    (fun _ _ => trivial) (fun _ _ => trivial)

end RePPL.Inference.Marginal.Frame.Case
