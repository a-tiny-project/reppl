module

public import RePPL.Ch.Meaning.Space.Types
public import RePPL.Ch.Syntax.Binding.Append

@[expose] public section

/-! # Environments of appended contexts

`join L front back` is the environment of `L ++ Δ` made of an environment of
the front and one of the back. A variable placed by `inFront` reads the front
there (`lookup_join_inFront`), and one placed by `inBack L` reads the back
(`lookup_join_inBack`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.Append

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding.Append
open RePPL.Ch.Meaning.Space.Types (environment lookup)

variable {Δ : Ctx}

/-- The environment of an appended context, from its front and its back. -/
noncomputable def join : (L : Ctx) → (environment L).Carrier → (environment Δ).Carrier →
    (environment (L ++ Δ)).Carrier
  | [], _, back => back
  | _ :: L, (head, front), back => (head, join L front back)

theorem lookup_join_inFront : {L : Ctx} → {ty : Ty} → (boundVar : Var L ty) →
    (front : (environment L).Carrier) → (back : (environment Δ).Carrier) →
      lookup (inFront (Δ := Δ) boundVar) (join L front back) = lookup boundVar front
  | _, _, .head, (_, _), _ => rfl
  | _, _, .tail boundVar, (_, front), back => lookup_join_inFront boundVar front back

theorem lookup_join_inBack : (L : Ctx) → (front : (environment L).Carrier) →
    (back : (environment Δ).Carrier) → {ty : Ty} → (boundVar : Var Δ ty) →
      lookup (inBack L boundVar) (join L front back) = lookup boundVar back
  | [], _, _, _, _ => rfl
  | _ :: L, (_, front), back, _, boundVar => lookup_join_inBack L front back boundVar

open Probability Probability.QuasiBorel

variable {Γ₀ : Ctx}

noncomputable def frontOf : (Γ₁ : Ctx) → Hom (environment (Γ₁ ++ Γ₀)) (environment Γ₁)
  | [] => Hom.constant (environment Γ₀) (environment []) ()
  | _ :: Γ₁ => Space.pair (Space.first _ _) (Hom.comp (frontOf Γ₁) (Space.second _ _))
termination_by structural Γ₁ => Γ₁

noncomputable def backOf : (Γ₁ : Ctx) → Hom (environment (Γ₁ ++ Γ₀)) (environment Γ₀)
  | [] => Hom.identity (environment Γ₀)
  | _ :: Γ₁ => Hom.comp (backOf Γ₁) (Space.second _ _)
termination_by structural Γ₁ => Γ₁

noncomputable def joinOf : (Γ₁ : Ctx) →
    Hom (Space.product (environment Γ₁) (environment Γ₀)) (environment (Γ₁ ++ Γ₀))
  | [] => Space.second (environment []) (environment Γ₀)
  | _ :: Γ₁ => Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
      (Hom.comp (joinOf Γ₁) (Space.productMap (Space.second _ _) (Hom.identity (environment Γ₀))))
termination_by structural Γ₁ => Γ₁

theorem frontOf_joinOf : (Γ₁ : Ctx) → (front : (environment Γ₁).Carrier) →
    (back : (environment Γ₀).Carrier) → frontOf (Γ₀ := Γ₀) Γ₁ (joinOf (Γ₀ := Γ₀) Γ₁ (front, back)) = front
  | [], _, _ => rfl
  | _ :: Γ₁, front, back => by
      show (front.1, frontOf (Γ₀ := Γ₀) Γ₁ (joinOf (Γ₀ := Γ₀) Γ₁ (front.2, back))) = front
      rw [frontOf_joinOf Γ₁ front.2 back]
      rfl

theorem backOf_joinOf : (Γ₁ : Ctx) → (front : (environment Γ₁).Carrier) →
    (back : (environment Γ₀).Carrier) → backOf (Γ₀ := Γ₀) Γ₁ (joinOf (Γ₀ := Γ₀) Γ₁ (front, back)) = back
  | [], _, _ => rfl
  | _ :: Γ₁, front, back => backOf_joinOf Γ₁ front.2 back

theorem lookup_inFront : {Γ₁ : Ctx} → {ty : Ty} → (boundVar : Var Γ₁ ty) →
    (point : (environment (Γ₁ ++ Γ₀)).Carrier) →
      Space.Types.lookup (@inFront Γ₀ _ _ boundVar) point = Space.Types.lookup boundVar (frontOf (Γ₀ := Γ₀) Γ₁ point)
  | _, _, .head, _ => rfl
  | _, _, .tail boundVar, point => lookup_inFront boundVar point.2

theorem environment_ext : {Γ : Ctx} → {first second : (environment Γ).Carrier} →
    (∀ {ty : Ty} (boundVar : Var Γ ty),
      Space.Types.lookup boundVar first = Space.Types.lookup boundVar second) → first = second
  | [], _, _, _ => rfl
  | _ :: _, _, _, agree => Prod.ext (agree .head) (environment_ext fun boundVar => agree (.tail boundVar))

end RePPL.Ch.Meaning.Space.Append
