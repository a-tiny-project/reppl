module

public import RePPL.Ch.Syntax.Binding.Append

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

inductive Suffix : Ctx → Ctx → Type
  | refl {Γ : Ctx} : Suffix Γ Γ
  | cons {Γ Δ : Ctx} {A : Ty} : Suffix Γ Δ → Suffix Γ (A :: Δ)

namespace Suffix

def var {Γ Δ : Ctx} (ending : Suffix Γ Δ) {ty : Ty} (boundVar : Var Γ ty) : Var Δ ty :=
  match ending with
  | .refl => boundVar
  | .cons ending => .tail (ending.var boundVar)

theorem length_le : {Γ Δ : Ctx} → Suffix Γ Δ → Γ.length ≤ Δ.length
  | _, _, .refl => Nat.le_refl _
  | _, _, .cons ending => Nat.le_succ_of_le (length_le ending)

theorem unique : {Γ Δ : Ctx} → (first second : Suffix Γ Δ) → first = second
  | _, _, .refl, .refl => rfl
  | _, _, .refl, .cons second => absurd (length_le second) (Nat.not_succ_le_self _)
  | _, _, .cons first, .refl => absurd (length_le first) (Nat.not_succ_le_self _)
  | _, _, .cons first, .cons second => congrArg Suffix.cons (unique first second)

end Suffix

end RePPL.Ch.Syntax.Binding
