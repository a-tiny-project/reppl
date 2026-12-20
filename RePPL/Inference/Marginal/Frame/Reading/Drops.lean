module

public import RePPL.Inference.Marginal.Frame.Close
public import RePPL.Ch.Syntax.Binding.Drops

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Reading

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Close
open RePPL.Ch.Syntax.Binding.Append

variable {Γ Δ L : Ctx} {j : Judgment}

def frontThin : (L : Ctx) → Drops.Thin (L ++ Δ) Δ
  | [] => .refl Δ
  | A :: L => .drop (L ++ Δ) Δ A (frontThin L)

theorem frontThin_rename : (L : Ctx) → ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
    (frontThin (Δ := Δ) L).rename boundVar = dropFront L boundVar
  | [], _, _ => rfl
  | _ :: _, _, .head => rfl
  | _ :: L, _, .tail boundVar => frontThin_rename L boundVar

theorem call_vals (reads : Reads Δ L Γ) (M : Phrase Γ j) :
    M.call (Reads.vals Γ reads) = M.subst reads.subst := by
  have same : @Assignment.substitution _ _ (Reads.vals Γ reads) = @Reads.subst _ _ _ reads := by
    funext ty boundVar
    exact Reads.vals_get Γ reads boundVar
  exact congrArg (fun images : Substitution Γ (L ++ Δ) => M.subst images) same

theorem translate_of_drops (b : Frame Δ Γ) {M : Phrase Γ j} {ready : Phrase (b.latents ++ Δ) j}
    {M' : Phrase Δ j} (reads : M.call (Reads.vals Γ b.reads) = ready)
    (drops : Drops (b.latents ++ Δ) Δ (frontThin b.latents) j ready M') : b.translate M = some M' := by
  have same : M.subst b.reads.subst = ready := (call_vals b.reads M).symm.trans reads
  have front : @Drops.Thin.rename _ _ (frontThin (Δ := Δ) b.latents) = @dropFront Δ b.latents := by
    funext ty boundVar
    exact frontThin_rename b.latents boundVar
  show PartialRenaming.renameOption (M.subst b.reads.subst) (dropFront b.latents) = some M'
  exact (congrArg (fun phrase => PartialRenaming.renameOption phrase (dropFront b.latents)) same).trans
    ((congrArg (fun reading : PartialRenaming (b.latents ++ Δ) Δ =>
      PartialRenaming.renameOption ready reading) front).symm.trans (Drops.sound drops))

theorem renameOption_of_drops {L : Ctx} {value ready : Phrase (L ++ Δ) j} {erased : Phrase Δ j}
    (same : value = ready)
    (drops : Drops (L ++ Δ) Δ (frontThin L) j ready erased) :
    PartialRenaming.renameOption value (dropFront L) = some erased := by
  have front : @Drops.Thin.rename _ _ (frontThin (Δ := Δ) L) = @dropFront Δ L := by
    funext ty boundVar
    exact frontThin_rename L boundVar
  rw [same, ← front]
  exact Drops.sound drops

def headThin (A : Ty) (Γ : Ctx) : Drops.Thin (A :: Γ) Γ :=
  .drop Γ Γ A (.refl Γ)

theorem headThin_rename (A : Ty) (Γ : Ctx) : ∀ {ty : Ty} (boundVar : Var (A :: Γ) ty),
    (headThin A Γ).rename boundVar = dropHead boundVar
  | _, .head => rfl
  | _, .tail _ => rfl

theorem renameOption_dropHead_of_drops {A : Ty} {Γ : Ctx} {value ready : Phrase (A :: Γ) j}
    {erased : Phrase Γ j} (same : value = ready)
    (drops : Drops (A :: Γ) Γ (headThin A Γ) j ready erased) :
    PartialRenaming.renameOption value dropHead = some erased := by
  have head : @Drops.Thin.rename _ _ (headThin A Γ) = @dropHead A Γ := by
    funext ty boundVar
    exact headThin_rename A Γ boundVar
  rw [same, ← head]
  exact Drops.sound drops

end RePPL.Inference.Marginal.Frame.Reading
