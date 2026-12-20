module

public import RePPL.Inference.Marginal.Frame.Alike
public import RePPL.Inference.Marginal.Frame.Through

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Rooted

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Γ₀ Δ Δ₀ L : Ctx} {A B P R W stat obs : Ty} {g h : Grade}

def placeOnly (P : Ty) (L : Ctx) : PartialRenaming (P :: L) [P]
  | _, .head => some .head
  | _, .tail _ => none

def atPlace (place : Val Δ P) : Substitution [P] Δ
  | _, .head => place

theorem rooted_kernel {cell : Cell Δ L W} {statistic : Val [cell.param] cell.stat}
    (reads : PartialRenaming.renameOption cell.statistic (placeOnly cell.param L) = some statistic)
    (statisticSafe : Safe statistic Measure.Set.univ) (placeSafe : Safe cell.place Measure.Set.univ)
    (cellSafe : Safe cell.statistic Measure.Set.univ)
    (rootPlaceSafe : Safe (statistic.subst (atPlace cell.place)) Measure.Set.univ)
    (rootSafe : Safe (Cell.root (L := L) cell.family (statistic.subst (atPlace cell.place))).statistic
      Measure.Set.univ)
    (residual : (environment Δ).Carrier) (latent : (environment L).Carrier) :
    (Cell.root (L := L) cell.family (statistic.subst (atPlace cell.place))).kernel rootPlaceSafe rootSafe
        (residual, latent) =
      cell.kernel placeSafe cellSafe (residual, latent) := by
  rw [Cell.kernel_root, Cell.kernel_apply,
    Safe.Meaning.subst_at statistic statisticSafe (atPlace cell.place) (fun | .head => placeSafe)
      rootPlaceSafe residual (Safe.Meaning.meaning cell.place placeSafe residual, ()) (fun | .head => rfl),
    Safe.PartialRenaming.meaning_at cell.statistic statistic _ reads cellSafe statisticSafe
      (Safe.Meaning.meaning cell.place placeSafe residual, latent)
      (Safe.Meaning.meaning cell.place placeSafe residual, ()) fun
        | .head, _, found => by cases found; rfl
        | .tail _, _, found => by cases found]
  rfl

inductive Cells.Rooted : {L : Ctx} → Cells Δ L → Cells Δ L → Prop
  | nil : Rooted .nil .nil
  | settle {L : Ctx} {W : Ty} {cell : Cell Δ L W} {statistic : Val [cell.param] cell.stat}
      {rest rest' : Cells Δ L}
      (reads : PartialRenaming.renameOption cell.statistic (placeOnly cell.param L) = some statistic)
      (statisticSafe : Safe statistic Measure.Set.univ) :
      Rooted rest rest' →
        Rooted (.cons cell rest)
          (.cons (Cell.root cell.family (statistic.subst (atPlace cell.place))) rest')
  | keep {L : Ctx} {W : Ty} {cell : Cell Δ L W} {rest rest' : Cells Δ L} :
      Rooted rest rest' → Rooted (.cons cell rest) (.cons cell rest')

theorem Cells.Rooted.refl : {L : Ctx} → (cells : Cells Δ L) → Cells.Rooted cells cells
  | _, .nil => .nil
  | _, .cons _ rest => .keep (Cells.Rooted.refl rest)

theorem Cells.Rooted.alike : {L : Ctx} → {cells cells' : Cells Δ L} → Cells.Rooted cells cells' →
    Cells.Alike cells cells'
  | _, _, _, .nil => .nil
  | _, _, _, .keep inner => .cons (.refl _) inner.alike
  | _, _, _, .settle reads statisticSafe inner =>
      .cons ⟨fun place => Safe.subst _ _ (fun | .head => place) statisticSafe,
        fun _ _ => Safe.var _, fun place stat place' stat' point =>
          rooted_kernel reads statisticSafe place stat place' stat' point.1 point.2⟩ inner.alike

theorem Cells.Rooted.defined {cells cells' : Cells Δ L} (rooted : Cells.Rooted cells cells') :
    cells.Defined → cells'.Defined :=
  rooted.alike.defined

theorem Cells.Rooted.law {cells cells' : Cells Δ L} (rooted : Cells.Rooted cells cells')
    (safe : cells.Defined) (safe' : cells'.Defined) (residual : (environment Δ).Carrier) :
    cells'.law safe' residual = cells.law safe residual :=
  rooted.alike.law safe safe' residual

theorem Cells.Rooted.same {b : Frame Δ Γ} {cells' : Cells Δ b.latents}
    (rooted : Cells.Rooted b.cells cells') : b.Same ⟨b.latents, cells', b.reads⟩ :=
  rooted.alike.same

theorem moved_placeOnly (F : CellFamily stat W obs) {param : Ty} {statistic : Val (param :: L) stat}
    {observedMap : Val (R :: L) obs} {settled : Val [param] stat} {observation : Val [R] obs}
    (statisticReads : PartialRenaming.renameOption statistic (placeOnly param L) = some settled)
    (observedReads : PartialRenaming.renameOption observedMap (placeOnly R L) = some observation) :
    PartialRenaming.renameOption (RePPL.Inference.Marginal.Frame.Through.movedStatistic F statistic observedMap)
        (placeOnly (.product param R) L) =
      some (RePPL.Inference.Marginal.Frame.Through.movedStatistic (L := []) F settled observation) := by
  unfold RePPL.Inference.Marginal.Frame.Through.movedStatistic
  rw [PartialRenaming.renameOption_subst F.move (fun boundVar => some boundVar)
      (placeOnly (.product param R) L) _
      (two (settled.subst (RePPL.Inference.Marginal.Frame.Pack.under (.projectFirst (.var .head))))
        (observation.subst (RePPL.Inference.Marginal.Frame.Pack.under (.projectSecond (.var .head))))) fun
      | .head => by
          show PartialRenaming.renameOption (statistic.subst (RePPL.Inference.Marginal.Frame.Pack.under (.projectFirst (.var .head))))
            (placeOnly _ L) = _
          rw [PartialRenaming.renameOption_subst statistic (placeOnly param L) (placeOnly _ L) _
            (RePPL.Inference.Marginal.Frame.Pack.under (.projectFirst (.var .head))) (fun | .head => rfl | .tail _ => rfl),
            statisticReads]
          rfl
      | .tail .head => by
          show PartialRenaming.renameOption (observedMap.subst (RePPL.Inference.Marginal.Frame.Pack.under (.projectSecond (.var .head))))
            (placeOnly _ L) = _
          rw [PartialRenaming.renameOption_subst observedMap (placeOnly R L) (placeOnly _ L) _
            (RePPL.Inference.Marginal.Frame.Pack.under (.projectSecond (.var .head))) (fun | .head => rfl | .tail _ => rfl),
            observedReads]
          rfl,
    PartialRenaming.renameOption_identity]
  rfl

end RePPL.Inference.Marginal.Frame.Rooted
