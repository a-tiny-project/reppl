module
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Tactic.Lemmas

public import RePPL.Inference.Marginal.Frame.KeyForce

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.TableForce

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Meaning.FirstOrder.MemoCache (keyedCacheTy)
open RePPL.Inference.Marginal.Cell RePPL.Inference.Marginal.KeyedTable
open RePPL.Inference.Marginal.CellCode (CellFamily TableStat)
open RePPL.Inference.Marginal.Frame.Extend (drawn_cells law_cons root_kernel unit_apply extend_apply)
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Leaves
open RePPL.Inference.Marginal.Frame.ForceAt

variable {Γ Γ₀ Δ Δ₀ L : Ctx} {key stat value obs A B : Ty} {g h : Grade}
  (keyType : Key key)
  (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)

noncomputable abbrev keyDraw (place : Val Δ (TableStat key stat value)) (key' : Val Δ key) : Code Δ .prob value :=
  drawAt F.store.toDrawFamily (RePPL.Inference.Marginal.CellFamily.tableRead keyType place key')

abbrev heldAt (place : Val Δ (TableStat key stat value)) (key' : Val Δ key) :
    Val (value :: Δ) (TableStat key stat value) :=
  ch% held ⊢ (KeyedStore.writeOver keyType key' (inr held) place.1, place.2)

theorem heldAt_safe {place : Val Δ (TableStat key stat value)} {key' : Val Δ key}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ) :
    Safe (heldAt keyType place key') Measure.Set.univ :=
  Safe.pair (KeyedStore.writeOver_safe keyType (Safe.weaken keySafe) (Safe.inr (Safe.var _))
    (Safe.projectFirst (Safe.weaken placeSafe))) (Safe.projectSecond (Safe.weaken placeSafe))

theorem heldAt_apply [DecidableEq (space key).Carrier] {place : Val Δ (TableStat key stat value)}
    {key' : Val Δ key} (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (v : (space value).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (heldAt keyType place key') (heldAt_safe keyType placeSafe keySafe)
        ((v, residual) : (environment (value :: Δ)).Carrier) =
      RePPL.Inference.Marginal.CellFamily.tableWrite (Safe.Meaning.meaning key' keySafe residual)
        (Safe.Meaning.meaning place placeSafe residual) (Sum.inr v) := by
  have atSafe : Safe (key'.weaken value) Measure.Set.univ := Safe.weaken keySafe
  have cellSafe : Safe (.inr (.var .head) : Val (value :: Δ) (.sum stat value)) Measure.Set.univ :=
    Safe.inr (Safe.var _)
  have weakPlace : Safe (place.weaken value) Measure.Set.univ := Safe.weaken placeSafe
  have storeSafe : Safe (.projectFirst (place.weaken value) :
      Val (value :: Δ) (keyedCacheTy key (.sum stat value))) Measure.Set.univ :=
    Safe.projectFirst weakPlace
  refine (Safe.Rules.pair_apply _ _ _ (KeyedStore.writeOver_safe keyType atSafe cellSafe storeSafe)
    (Safe.projectSecond weakPlace) _).trans ?_
  rw [KeyedStore.writeOver_apply keyType atSafe cellSafe storeSafe,
    Safe.Rules.projectSecond_apply _ _ weakPlace, Safe.Rules.projectFirst_apply _ _ weakPlace,
    Safe.Rules.inr_apply _ _ (Safe.var _), Safe.Values.var_apply,
    Safe.Meaning.weaken key' keySafe atSafe v residual,
    Safe.Meaning.weaken place placeSafe weakPlace v residual]
  rfl

theorem store_cell (c : (space (.sum stat value)).Carrier) :
    F.store.drawLaw c = cell (drawLaw F.drawProb) c := by
  show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning F.storeDraw F.storeDraw_safe (c, ())) = _
  rw [F.storeDraw_meaning]
  exact cellProb_embed F.drawProb c

variable [DecidableEq (space key).Carrier]

theorem keyDraw_law {place : Val Δ (TableStat key stat value)} {key' : Val Δ key}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (drawSafe : Safe (keyDraw keyType F place key') Measure.Set.univ)
    (residual : (environment Δ).Carrier) :
    law (keyDraw keyType F place key') drawSafe residual =
      cell (drawLaw F.drawProb)
        (RePPL.Inference.Marginal.CellFamily.tableGet keyType
          (Safe.Meaning.meaning key' keySafe residual, (Safe.Meaning.meaning place placeSafe residual, ()))) := by
  have readSafe := RePPL.Inference.Marginal.CellFamily.tableRead_safe keyType placeSafe keySafe
  refine (forced_draw F.store.toDrawFamily _ readSafe drawSafe residual).trans ?_
  rw [RePPL.Inference.Marginal.CellFamily.tableRead_apply keyType place key' placeSafe keySafe residual,
    ← RePPL.Inference.Marginal.CellFamily.tableGet_apply]
  exact store_cell F _

theorem table_forces {place : Val Δ (TableStat key stat value)} {key' : Val Δ key} {rest : Cells Δ L}
    {reads : Reads Δ (.arrow key value :: L) Γ} (keySafe : Safe key' Measure.Set.univ) :
    Frame.Forces
      (⟨.arrow key value :: L,
        .cons (Cell.root (F.table keyType valueEvidence).toDrawFamily place) rest, reads⟩ : Frame Δ Γ)
      (keyDraw keyType F place key')
      ⟨.arrow key value :: L,
        .cons (Cell.root (F.table keyType valueEvidence).toDrawFamily (heldAt keyType place key'))
          (rest.weaken value),
        reads.weaken value⟩ :=
  KeyForce.forces keySafe
    (fun placeSafe => Safe.subst _ _
      (fun | .head => RePPL.Inference.Marginal.CellFamily.tableRead_safe keyType placeSafe keySafe)
      F.store.drawSafe)
    (fun placeSafe => heldAt_safe keyType placeSafe keySafe)
    fun placeSafe residual => by
      have joint := TableLatent.table_force_joint keyType valueEvidence F.drawProb
        (RePPL.Inference.Marginal.CellFamily.tableGet keyType) (RePPL.Ch.MemScope.Cache.keyEquality keyType)
        (Safe.Meaning.meaning key' keySafe residual) (Safe.Meaning.meaning place placeSafe residual, ())
        (RePPL.Inference.Marginal.CellFamily.tableNext keyType (Safe.Meaning.meaning key' keySafe residual)
          (Safe.Meaning.meaning place placeSafe residual))
        (RePPL.Inference.Marginal.CellFamily.tableGet_next_same keyType _ _)
        (fun other c different => RePPL.Inference.Marginal.CellFamily.tableGet_next_other keyType _ _ other c different)
      rw [RePPL.Inference.Marginal.CellFamily.table_drawLaw, keyDraw_law keyType F placeSafe keySafe]
      refine joint.trans (SFinite.bind_congr rfl fun v => ?_)
      rw [Hom.comp_apply, pair_at, identity_at, TableLatent.tableExit_at, SFinite.bindContext_apply,
        Hom.comp_apply, Hom.comp_apply]
      erw [heldAt_apply keyType placeSafe keySafe v residual]
      rw [RePPL.Inference.Marginal.CellFamily.table_drawLaw, RePPL.Inference.Marginal.CellFamily.tableNext_apply]
      rfl

theorem table_held {place : Val Δ (TableStat key stat value)} {key' : Val Δ key}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (heldSafe : Safe (heldAt keyType place key') Measure.Set.univ)
    (v : (space value).Carrier) (residual : (environment Δ).Carrier) :
    SFinite.Concentrated
      ((F.table keyType valueEvidence).drawLaw (Safe.Meaning.meaning (heldAt keyType place key') heldSafe (v, residual)))
      fun table => table (Safe.Meaning.meaning key' keySafe residual) = v := by
  have statistic : Safe.Meaning.meaning (heldAt keyType place key') heldSafe (v, residual) =
      RePPL.Inference.Marginal.CellFamily.tableWrite (Safe.Meaning.meaning key' keySafe residual)
        (Safe.Meaning.meaning place placeSafe residual) (Sum.inr v) :=
    heldAt_apply keyType placeSafe keySafe v residual
  rw [statistic, RePPL.Inference.Marginal.CellFamily.table_drawLaw]
  intro Y left right agree
  refine TableLatent.table_held keyType valueEvidence F.drawProb (RePPL.Inference.Marginal.CellFamily.tableGet keyType)
    (RePPL.Ch.MemScope.Cache.keyEquality keyType) (Safe.Meaning.meaning key' keySafe residual)
    (RePPL.Inference.Marginal.CellFamily.tableWrite (Safe.Meaning.meaning key' keySafe residual)
      (Safe.Meaning.meaning place placeSafe residual) (Sum.inr v), ())
    (RePPL.Inference.Marginal.CellFamily.tableNext keyType (Safe.Meaning.meaning key' keySafe residual)
      (RePPL.Inference.Marginal.CellFamily.tableWrite (Safe.Meaning.meaning key' keySafe residual)
        (Safe.Meaning.meaning place placeSafe residual) (Sum.inr v)))
    (RePPL.Inference.Marginal.CellFamily.tableGet_next_same keyType _ _)
    (fun other c different => RePPL.Inference.Marginal.CellFamily.tableGet_next_other keyType _ _ other c different)
    v ((RePPL.Inference.Marginal.CellFamily.tableGet_apply keyType _ _).trans
      (RePPL.Inference.Marginal.CellFamily.tableCell_write_same keyType _ _ _)) left right agree

noncomputable abbrev heldFrame (place : Val Δ (TableStat key stat value)) (key' : Val Δ key) (rest : Cells (value :: Δ) L)
    (reads : Reads (value :: Δ) (.arrow key value :: L) Γ) : Frame (value :: Δ) Γ :=
  KeyForce.heldFrame (F.table keyType valueEvidence).toDrawFamily (heldAt keyType place key') rest reads

abbrev heldValue (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) :
    Val ((.arrow key value :: L) ++ .unit :: value :: Δ) A :=
  KeyForce.heldValue body

noncomputable abbrev heldRead (place : Val Δ (TableStat key stat value)) (key' : Val Δ key) (rest : Cells (value :: Δ) L)
    (reads : Reads (value :: Δ) (.arrow key value :: L) Γ)
    (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) : Frame (.unit :: value :: Δ) (A :: Γ) :=
  KeyForce.heldRead (F.table keyType valueEvidence).toDrawFamily (heldAt keyType place key') rest reads body

theorem held_same {place : Val Δ (TableStat key stat value)} {key' : Val Δ key}
    {rest : Cells (value :: Δ) L} {reads : Reads (value :: Δ) (.arrow key value :: L) Γ}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
    {at_ : Val ((.arrow key value :: L) ++ value :: Δ) key}
    (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) (bodySafe : Safe body Measure.Set.univ)
    (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
    (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key value :: L)) = some (key'.weaken value))
    (safe : (heldFrame keyType valueEvidence F place key' rest reads).Defined) :
    ((heldFrame keyType valueEvidence F place key' rest reads).alias read).Same
      (heldRead keyType valueEvidence F place key' rest reads body) :=
  KeyForce.held_same keySafe
    (fun heldSafe v residual => table_held keyType valueEvidence F placeSafe keySafe heldSafe v residual)
    read readSafe body bodySafe reading readsKey safe

theorem J.readHeld {place : Val Δ (TableStat key stat value)} {key' : Val Δ key}
    {rest : Cells (value :: Δ) L} {reads : Reads (value :: Δ) (.arrow key value :: L) Γ}
    (placeSafe : Safe place Measure.Set.univ) (keySafe : Safe key' Measure.Set.univ)
    (read : Val Γ A) (readSafe : Safe read Measure.Set.univ)
    {at_ : Val ((.arrow key value :: L) ++ value :: Δ) key}
    (body : Val (value :: ((.arrow key value :: L) ++ value :: Δ)) A) (bodySafe : Safe body Measure.Set.univ)
    (reading : read.subst reads.subst = body.subst (Substitution.single (Phrase.app (Phrase.var .head) at_)))
    (readsKey : PartialRenaming.renameOption at_ (dropFront (.arrow key value :: L)) = some (key'.weaken value)) :
    J .refl .refl (heldFrame keyType valueEvidence F place key' rest reads)
      (Phrase.ret read) (Phrase.ret .unit) (heldRead keyType valueEvidence F place key' rest reads body) :=
  KeyForce.J.readHeld keySafe
    (fun heldSafe v residual => table_held keyType valueEvidence F placeSafe keySafe heldSafe v residual)
    read readSafe body bodySafe reading readsKey

end RePPL.Inference.Marginal.Frame.TableForce
