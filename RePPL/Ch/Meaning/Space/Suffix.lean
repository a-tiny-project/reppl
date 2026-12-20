module

public import RePPL.Ch.Meaning.Space.Append
public import RePPL.Ch.Syntax.Binding.Suffix

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Suffix

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

noncomputable def env {Γ Δ : Ctx} (ending : Suffix Γ Δ) : Hom (environment Δ) (environment Γ) :=
  match ending with
  | .refl => Hom.identity _
  | @cons _ Δ A ending => Hom.comp ending.env (Space.second (space A) (environment Δ))

theorem lookup_env {Γ Δ : Ctx} (ending : Suffix Γ Δ) {ty : Ty} (boundVar : Var Γ ty)
    (point : (environment Δ).Carrier) :
    Space.Types.lookup (ending.var boundVar) point = Space.Types.lookup boundVar (ending.env point) := by
  induction ending with
  | refl => rfl
  | cons ending induction => exact induction point.2

theorem env_comp : {Γ Γ₀ Γ₁ : Ctx} → (first : Suffix Γ₀ Γ) → (second : Suffix Γ₁ Γ₀) →
    (whole : Suffix Γ₁ Γ) → (point : (environment Γ).Carrier) →
      whole.env point = second.env (first.env point)
  | _, _, _, .refl, second, whole, _ => by rw [unique whole second]; rfl
  | _, _, _, .cons first, second, .cons whole, point => env_comp first second whole point.2
  | _, _, _, .cons first, second, .refl, _ =>
      absurd (Nat.le_trans (length_le second) (length_le first)) (Nat.not_succ_le_self _)

end RePPL.Ch.Syntax.Binding.Suffix
