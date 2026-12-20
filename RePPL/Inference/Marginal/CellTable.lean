module

import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Inference.Marginal.CellStore
public import RePPL.Inference.Marginal.KeyedStore
public import RePPL.Inference.Marginal.TableLatent
public import RePPL.Inference.Marginal.Sequence
public import RePPL.Ch.MemScope.Cache

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.CellCode

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.FirstOrder.MemoCache (keyedCacheTy)
open RePPL.Ch.Meaning.Memo.Cache.Keyed (overlay overlay_apply overlayAt_safe overlayAt_apply)
open RePPL.Inference.Marginal.Cell RePPL.Inference.Marginal.KeyedTable

variable {key stat value obs : Ty}

abbrev TableStat (key stat value : Ty) : Ty := .product (keyedCacheTy key (.sum stat value)) stat

end RePPL.Inference.Marginal.CellCode

namespace RePPL.Inference.Marginal.CellFamily

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.FirstOrder.MemoCache (keyedCacheTy)
open RePPL.Ch.Meaning.Memo.Cache.Keyed (overlay overlay_apply overlayAt_safe overlayAt_apply)
open RePPL.Inference.Marginal.Cell RePPL.Inference.Marginal.KeyedTable
open RePPL.Inference.Marginal RePPL.Inference.Marginal.CellCode

variable {key stat value obs : Ty}

variable (keyType : Key key)

@[reducible] def tableRead {context : Ctx} (statistic : Val context (TableStat key stat value))
    (at_ : Val context key) : Val context (.sum stat value) :=
  let read : Val context (.arrow key (.sum stat value)) :=
    ch% FirstOrder.MemoCache.Keyed.overlayAt keyType statistic.1 (fun _ => inl statistic.2)
  ch% read at_

theorem tableRead_safe {context : Ctx} {statistic : Val context (TableStat key stat value)}
    {at_ : Val context key} (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ) :
    Safe (tableRead keyType statistic at_) Measure.Set.univ :=
  Safe.app (overlayAt_safe keyType (Safe.projectFirst statisticSafe)
    (Safe.lam (Safe.inl (Safe.projectSecond (Safe.weaken statisticSafe))))) atSafe

noncomputable def tablePrior (statistic : (space (TableStat key stat value)).Carrier) :
    (space (.arrow key (.sum stat value))).Carrier :=
  Hom.constant _ _ (Sum.inl statistic.2)

noncomputable def tableCell (statistic : (space (TableStat key stat value)).Carrier)
    (at_ : (space key).Carrier) : (space (.sum stat value)).Carrier :=
  overlay keyType (FirstOrder.List.decode statistic.1) (tablePrior statistic) at_

variable (F : CellFamily stat value obs)

noncomputable def tableGet :
    Hom (environment [key, TableStat key stat value]) (space (.sum stat value)) :=
  Safe.Meaning.meaning (tableRead keyType (.var (.tail .head)) (.var .head))
    (tableRead_safe keyType (Safe.var _) (Safe.var _))

noncomputable def tableWrite [DecidableEq (space key).Carrier] (at_ : (space key).Carrier)
    (statistic : (space (TableStat key stat value)).Carrier)
    (c : (space (.sum stat value)).Carrier) : (space (TableStat key stat value)).Carrier :=
  (FirstOrder.List.encode (element := .product key (.sum stat value))
    ((at_, c) :: (FirstOrder.List.decode statistic.1).filter fun entry => entry.1 ≠ at_), statistic.2)

noncomputable def tableNext (at_ : (space key).Carrier) (statistic : (space (TableStat key stat value)).Carrier) :
    Hom (space (.sum stat value)) (environment [TableStat key stat value]) :=
  Space.pair
    (Space.pair
      (Hom.comp (Safe.Meaning.meaning (KeyedStore.writeCode keyType)
          (KeyedStore.writeCode_safe keyType))
        (Space.pair (Hom.identity _) (Hom.constant _ _ (at_, (statistic.1, ())))))
      (Hom.constant _ _ statistic.2))
    (Hom.constant _ _ ())

theorem tableNext_apply [DecidableEq (space key).Carrier] (at_ : (space key).Carrier)
    (statistic : (space (TableStat key stat value)).Carrier) (c : (space (.sum stat value)).Carrier) :
    tableNext keyType at_ statistic c = (tableWrite at_ statistic c, ()) := by
  show ((Safe.Meaning.meaning (KeyedStore.writeCode keyType)
    (KeyedStore.writeCode_safe keyType)
    ((c, (at_, (statistic.1, ()))) :
      (environment [.sum stat value, key, keyedCacheTy key (.sum stat value)]).Carrier),
    statistic.2), ()) = _
  rw [KeyedStore.write_apply]
  rfl

def tableAt : Substitution [value, obs] [.arrow key value, .product key obs]
  | _, .head => .app (.var .head) (.projectFirst (.var (.tail .head)))
  | _, .tail .head => .projectSecond (.var (.tail .head))

theorem tableAt_images : ∀ {ty : Ty} (boundVar : Var [value, obs] ty),
    Safe (tableAt (key := key) boundVar) Measure.Set.univ
  | _, .head => Safe.app (Safe.var _) (Safe.projectFirst (Safe.var _))
  | _, .tail .head => Safe.projectSecond (Safe.var _)

def cellAt : Substitution [.sum stat value, obs] [TableStat key stat value, .product key obs]
  | _, .head => tableRead keyType (.var .head) (.projectFirst (.var (.tail .head)))
  | _, .tail .head => .projectSecond (.var (.tail .head))

theorem cellAt_images : ∀ {ty : Ty} (boundVar : Var [.sum stat value, obs] ty),
    Safe (cellAt (obs := obs) keyType boundVar) Measure.Set.univ
  | _, .head => tableRead_safe keyType (Safe.var _) (Safe.projectFirst (Safe.var _))
  | _, .tail .head => Safe.projectSecond (Safe.var _)

def writeAt : Substitution [.sum stat value, key, keyedCacheTy key (.sum stat value)]
    [TableStat key stat value, .product key obs]
  | _, .head => F.cellMove.subst (cellAt keyType)
  | _, .tail .head => .projectFirst (.var (.tail .head))
  | _, .tail (.tail .head) => .projectFirst (.var .head)

theorem writeAt_images : ∀ {ty : Ty} (boundVar : Var [.sum stat value, key, keyedCacheTy key (.sum stat value)] ty),
    Safe (F.writeAt keyType boundVar) Measure.Set.univ
  | _, .head => Safe.subst _ _ (cellAt_images keyType) F.cellMove_safe
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail .head) => Safe.projectFirst (Safe.var _)

abbrev tableBody : Code [key, TableStat key stat value] .prob value :=
  ch% table, address ⊢ F.storeDraw (tableRead keyType table address)

theorem tableBody_safe : Safe (F.tableBody keyType) Measure.Set.univ :=
  Safe.subst _ _ (fun | .head => tableRead_safe keyType (Safe.var _) (Safe.var _)) F.storeDraw_safe

abbrev tableMove : Val [TableStat key stat value, .product key obs] (TableStat key stat value) :=
  let updated := (KeyedStore.writeCode keyType).subst (F.writeAt keyType)
  ch% observation, table ⊢ (updated, table.2)

theorem tableMove_safe : Safe (F.tableMove keyType) Measure.Set.univ :=
  Safe.pair (Safe.subst _ _ (F.writeAt_images keyType) (KeyedStore.writeCode_safe keyType))
    (Safe.projectSecond (Safe.var _))

noncomputable def table (valueEvidence : Ch.Syntax.FirstOrder value) :
    CellFamily (TableStat key stat value) (.arrow key value) (.product key obs) where
  draw := .mem keyType (F.tableBody keyType)
  drawSafe := Safe.mem_firstOrder keyType (F.tableBody_safe keyType) valueEvidence
  likelihood := F.likelihood.subst tableAt
  weight := F.cellWeight.subst (cellAt keyType)
  move := F.tableMove keyType
  likelihoodSafe := Safe.subst _ _ tableAt_images F.likelihoodSafe
  weightSafe := Safe.subst _ _ (cellAt_images keyType) F.cellWeight_safe
  moveSafe := F.tableMove_safe keyType

noncomputable def drawProb : Hom (space stat) (Space.Monad.laws .prob (space value)) :=
  Hom.comp (Safe.Meaning.meaning F.draw F.drawSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment []) ()))

noncomputable def likelihoodValue (observation : (space obs).Carrier) :
    Hom (space value) (space (.real .nonneg)) :=
  Hom.comp (Safe.Meaning.meaning F.likelihood F.likelihoodSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment [obs]) (observation, ())))

noncomputable def weightValue (observation : (space obs).Carrier) :
    Hom (space stat) (space (.real .nonneg)) :=
  Hom.comp (Safe.Meaning.meaning F.weight F.weightSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment [obs]) (observation, ())))

theorem storeDraw_meaning (c : (space (.sum stat value)).Carrier) :
    Safe.Meaning.meaning F.storeDraw F.storeDraw_safe (c, ()) = cellProb F.drawProb c := by
  apply Space.Monad.Laws.embed_injective .prob (space value)
  cases c with
  | inl inner => exact F.store_drawLaw_inl inner
  | inr latent => exact (F.store_drawLaw_inr latent).trans (Space.Laws.embed_unit .prob latent).symm

variable [DecidableEq (space key).Carrier]

theorem tableRead_apply {context : Ctx} (statistic : Val context (TableStat key stat value))
    (at_ : Val context key) (statisticSafe : Safe statistic Measure.Set.univ)
    (atSafe : Safe at_ Measure.Set.univ) (input : (environment context).Carrier) :
    Safe.Meaning.meaning (tableRead keyType statistic at_)
        (tableRead_safe keyType statisticSafe atSafe) input =
      tableCell keyType (Safe.Meaning.meaning statistic statisticSafe input)
        (Safe.Meaning.meaning at_ atSafe input) := by
  have priorSafe : Safe (Phrase.lam (Phrase.inl (Phrase.projectSecond (statistic.weaken key)))
      : Val context (.arrow key (.sum stat value))) Measure.Set.univ :=
    Safe.lam (Safe.inl (Safe.projectSecond (Safe.weaken statisticSafe)))
  refine (Safe.Values.app_apply _ _ _ (overlayAt_safe keyType (Safe.projectFirst statisticSafe)
      priorSafe) atSafe input).trans ?_
  refine (overlayAt_apply keyType _ _ _ (Safe.projectFirst statisticSafe) priorSafe _ _).trans ?_
  rw [tableCell, overlay_apply, Safe.Rules.projectFirst_apply _ _ statisticSafe]
  have prior : ∀ k, Safe.Meaning.meaning (Phrase.lam (Phrase.inl (Phrase.projectSecond (statistic.weaken key)))
      : Val context (.arrow key (.sum stat value))) priorSafe input k =
        tablePrior (Safe.Meaning.meaning statistic statisticSafe input) k := fun k => by
    refine (Safe.Values.lam_apply _ _ (Safe.inl (Safe.projectSecond (Safe.weaken statisticSafe))) input k).trans ?_
    rw [Safe.Rules.inl_apply _ _ (Safe.projectSecond (Safe.weaken statisticSafe)),
      Safe.Rules.projectSecond_apply _ _ (Safe.weaken statisticSafe),
      Safe.Meaning.weaken (bound := key) statistic statisticSafe _ k input]
    rfl
  simp only [prior]

theorem tableGet_apply (at_ : (space key).Carrier) (statistic : (space (TableStat key stat value)).Carrier) :
    tableGet keyType (at_, (statistic, ())) = tableCell keyType statistic at_ :=
  (tableRead_apply keyType (.var (.tail .head)) (.var .head) (Safe.var _) (Safe.var _)
    ((at_, (statistic, ())) : (environment [key, TableStat key stat value]).Carrier)).trans (by
      rw [Safe.Values.var_apply, Safe.Values.var_apply]
      rfl)

theorem tableCell_write_same (at_ : (space key).Carrier) (statistic : (space (TableStat key stat value)).Carrier)
    (c : (space (.sum stat value)).Carrier) :
    tableCell keyType (tableWrite at_ statistic c) at_ = c := by
  rw [tableCell, tableWrite, FirstOrder.List.decode_encode]
  exact KeyedStore.read_written keyType _ _ at_ c

theorem tableCell_write_other (at_ k : (space key).Carrier)
    (statistic : (space (TableStat key stat value)).Carrier) (c : (space (.sum stat value)).Carrier)
    (different : k ≠ at_) :
    tableCell keyType (tableWrite at_ statistic c) k = tableCell keyType statistic k := by
  rw [tableCell, tableWrite, FirstOrder.List.decode_encode]
  exact (KeyedStore.read_other keyType _ _ at_ k c different).trans
    (KeyedStore.read_dropped keyType _ _ at_ k different)

theorem tableGet_next_same (at_ : (space key).Carrier) (statistic : (space (TableStat key stat value)).Carrier)
    (c : (space (.sum stat value)).Carrier) :
    tableGet keyType (at_, tableNext keyType at_ statistic c) = c := by
  rw [tableNext_apply, tableGet_apply, tableCell_write_same]

theorem tableGet_next_other (at_ : (space key).Carrier) (statistic : (space (TableStat key stat value)).Carrier)
    (k : (space key).Carrier) (c : (space (.sum stat value)).Carrier) (different : k ≠ at_) :
    tableGet keyType (k, tableNext keyType at_ statistic c) =
      tableGet keyType (k, (statistic, ())) := by
  rw [tableNext_apply, tableGet_apply, tableGet_apply, tableCell_write_other _ _ _ _ _ different]

omit [DecidableEq (space key).Carrier] in
theorem tableBody_apply (point : (environment [key, TableStat key stat value]).Carrier) :
    Safe.Meaning.meaning (F.tableBody keyType) (F.tableBody_safe keyType) point =
      cellProb F.drawProb (tableGet keyType point) :=
  (Safe.Meaning.subst_at F.storeDraw F.storeDraw_safe _
    (fun | .head => tableRead_safe keyType (Safe.var _) (Safe.var _))
    (F.tableBody_safe keyType) point (tableGet keyType point, ())
    fun | .head => rfl).trans (F.storeDraw_meaning _)

variable (valueEvidence : Ch.Syntax.FirstOrder value)

omit [DecidableEq (space key).Carrier] in
theorem table_drawLaw (statistic : (space (TableStat key stat value)).Carrier) :
    (F.table keyType valueEvidence).drawLaw statistic =
      SFinite.ofProbability
        (realize keyType valueEvidence F.drawProb (tableGet keyType) (statistic, ())) :=
  TableLatent.mem_law keyType valueEvidence (F.tableBody_safe keyType) F.drawProb
    (tableGet keyType) (statistic, ()) (statistic, ())
    fun at_ => F.tableBody_apply keyType (at_, (statistic, ()))

omit [DecidableEq (space key).Carrier] in
theorem table_likelihoodAt (at_ : (space key).Carrier) (observation : (space obs).Carrier) :
    (F.table keyType valueEvidence).likelihoodAt (at_, observation) =
      Hom.comp Ch.Meaning.Space.Types.finiteWeight
        (Hom.comp (F.likelihoodValue observation) (TableLatent.evalAt at_)) :=
  Hom.ext fun table => congrArg Ch.Meaning.Space.Types.finiteWeight
    (Safe.Meaning.subst_at F.likelihood F.likelihoodSafe tableAt tableAt_images _
      (table, ((at_, observation), ())) (table at_, (observation, ()))
      fun | .head => by simp (disch := safe) only [tableAt, meaning_simps]
          | .tail .head => by simp (disch := safe) only [tableAt, meaning_simps])

theorem cellAt_head (at_ : (space key).Carrier) (observation : (space obs).Carrier)
    (statistic : (space (TableStat key stat value)).Carrier) :
    Safe.Meaning.meaning (cellAt (obs := obs) keyType .head)
        (cellAt_images (obs := obs) keyType .head) (statistic, ((at_, observation), ())) =
      tableGet keyType (at_, (statistic, ())) :=
  (tableRead_apply keyType _ _ (Safe.var _) (Safe.projectFirst (Safe.var _)) _).trans (by
    rw [tableGet_apply, Safe.Values.var_apply, Safe.Rules.projectFirst_apply _ _ (Safe.var _),
      Safe.Values.var_apply]
    rfl)

theorem table_weightAt (at_ : (space key).Carrier) (observation : (space obs).Carrier)
    (statistic : (space (TableStat key stat value)).Carrier) :
    (F.table keyType valueEvidence).weightAt (at_, observation) statistic =
      Space.copair (F.weightAt observation) (F.likelihoodAt observation)
        (tableGet keyType (at_, (statistic, ()))) :=
  (congrArg Ch.Meaning.Space.Types.finiteWeight
    (Safe.Meaning.subst_at F.cellWeight F.cellWeight_safe (cellAt keyType)
      (cellAt_images keyType) _ (statistic, ((at_, observation), ()))
      (tableGet keyType (at_, (statistic, ())), (observation, ()))
      fun | .head => cellAt_head keyType at_ observation statistic
          | .tail .head => by simp (disch := safe) only [cellAt, meaning_simps])).trans (F.cellWeight_apply _ observation)

theorem table_moveAt (at_ : (space key).Carrier) (observation : (space obs).Carrier)
    (statistic : (space (TableStat key stat value)).Carrier) :
    (F.table keyType valueEvidence).moveAt (at_, observation) statistic =
      tableWrite at_ statistic
        (Space.copair (Hom.comp (Space.inl _ _) (F.moveAt observation)) (Space.inr _ _)
          (tableGet keyType (at_, (statistic, ())))) := by
  have moved : Safe.Meaning.meaning (F.cellMove.subst (cellAt keyType))
      (Safe.subst _ _ (cellAt_images keyType) F.cellMove_safe)
      (statistic, ((at_, observation), ())) =
        Space.copair (Hom.comp (Space.inl _ _) (F.moveAt observation)) (Space.inr _ _)
          (tableGet keyType (at_, (statistic, ()))) :=
    (Safe.Meaning.subst_at F.cellMove F.cellMove_safe (cellAt keyType)
      (cellAt_images keyType) _ (statistic, ((at_, observation), ()))
      (tableGet keyType (at_, (statistic, ())), (observation, ()))
      fun | .head => cellAt_head keyType at_ observation statistic
          | .tail .head => by simp (disch := safe) only [cellAt, meaning_simps]).trans (F.cellMove_apply _ observation)
  have written := Safe.Meaning.subst_at (KeyedStore.writeCode keyType)
    (KeyedStore.writeCode_safe keyType)
    (F.writeAt keyType) (F.writeAt_images keyType)
    (Safe.subst _ _ (F.writeAt_images keyType) (KeyedStore.writeCode_safe keyType))
    (statistic, ((at_, observation), ()))
    (Space.copair (Hom.comp (Space.inl _ _) (F.moveAt observation)) (Space.inr _ _)
      (tableGet keyType (at_, (statistic, ()))), (at_, (statistic.1, ())))
    fun | .head => moved
        | .tail .head => by simp (disch := safe) only [writeAt, meaning_simps]
        | .tail (.tail .head) => by simp (disch := safe) only [writeAt, meaning_simps]
  rw [KeyedStore.write_apply] at written
  show Safe.Meaning.meaning (F.tableMove keyType) (F.tableMove_safe keyType)
    (statistic, ((at_, observation), ())) = _
  rw [Safe.Rules.pair_apply _ _ _
      (Safe.subst _ _ (F.writeAt_images keyType) (KeyedStore.writeCode_safe keyType))
    (Safe.projectSecond (Safe.var _)), written, Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  rfl

theorem tableCell_movesAt
    (xs : List (space (.product key obs)).Carrier)
    (start : (space (TableStat key stat value)).Carrier) (k : (space key).Carrier) :
    tableCell keyType ((F.table keyType valueEvidence).movesAt xs start) k =
      Sum.map (F.movesAt (xs.filterMap fun entry => if k = entry.1 then some entry.2 else none))
        id (tableCell keyType start k) := by
  induction xs generalizing start with
  | nil =>
      rw [movesAt]
      cases tableCell keyType start k <;> rfl
  | cons entry rest ih =>
      obtain ⟨at_, observation⟩ := entry
      rw [movesAt, ih, table_moveAt, List.filterMap_cons]
      by_cases here : k = at_
      · subst at_
        rw [tableCell_write_same, tableGet_apply, ite_eq_left rfl]
        cases tableCell keyType start k <;> rfl
      · rw [tableCell_write_other _ _ _ _ _ here, ite_eq_right here]

theorem table_weightAt_movesAt
    (xs : List (space (.product key obs)).Carrier)
    (start : (space (TableStat key stat value)).Carrier)
    (k : (space key).Carrier) (observation : (space obs).Carrier) :
    (F.table keyType valueEvidence).weightAt (k, observation)
        ((F.table keyType valueEvidence).movesAt xs start) =
      Space.copair (F.weightAt observation) (F.likelihoodAt observation)
        (Sum.map (F.movesAt (xs.filterMap fun entry => if k = entry.1 then some entry.2 else none))
          id (tableCell keyType start k)) := by
  rw [table_weightAt, tableGet_apply, tableCell_movesAt]

theorem table_movesAt_perm
    (commute : ∀ left right start,
      F.moveAt left (F.moveAt right start) = F.moveAt right (F.moveAt left start))
    {xs ys : List (space (.product key obs)).Carrier} (perm : xs.Perm ys)
    (start : (space (TableStat key stat value)).Carrier) (k : (space key).Carrier) :
    tableCell keyType ((F.table keyType valueEvidence).movesAt xs start) k =
      tableCell keyType ((F.table keyType valueEvidence).movesAt ys start) k := by
  rw [tableCell_movesAt, tableCell_movesAt]
  exact congrArg (fun f => Sum.map f id (tableCell keyType start k))
    (funext (F.movesAt_perm commute (perm.filterMap _)))

noncomputable def tableKeys (statistic : (space (TableStat key stat value)).Carrier) :
    List (space key).Carrier :=
  (FirstOrder.List.decode statistic.1).map Prod.fst

theorem tableKeys_write (k : (space key).Carrier) (start : (space (TableStat key stat value)).Carrier)
    (cell : (space (.sum stat value)).Carrier) :
    tableKeys (tableWrite k start cell) = k :: (tableKeys start).filter (fun i => i ≠ k) := by
  rw [tableKeys, tableKeys, tableWrite, FirstOrder.List.decode_encode, List.map_cons, List.filter_map]
  rfl

theorem tableKeys_movesAt
    (xs : List (space (.product key obs)).Carrier)
    (start : (space (TableStat key stat value)).Carrier) (distinct : (tableKeys start).Nodup) :
    let keys := tableKeys ((F.table keyType valueEvidence).movesAt xs start)
    keys.Nodup ∧ ∀ k, k ∈ keys ↔ k ∈ xs.map Prod.fst ∨ k ∈ tableKeys start := by
  induction xs generalizing start with
  | nil => exact ⟨distinct, fun _ => by simp [movesAt]⟩
  | cons entry rest ih =>
      obtain ⟨at_, observation⟩ := entry
      rw [movesAt, table_moveAt]
      refine (ih _ ?_).imp_right ?_
      · rw [tableKeys_write, List.nodup_cons]
        exact ⟨by simp, List.Pairwise.filter _ distinct⟩
      · intro kept k
        rw [kept, tableKeys_write, List.map_cons, List.mem_cons, List.mem_cons, List.mem_filter]
        by_cases h : k = at_ <;> simp [h, or_comm]

theorem table_drawLaw_congr {statistic other : (space (TableStat key stat value)).Carrier}
    (same : ∀ at_, tableCell keyType statistic at_ = tableCell keyType other at_) :
    (F.table keyType valueEvidence).drawLaw statistic =
      (F.table keyType valueEvidence).drawLaw other := by
  refine Eq.trans ?_ (F.table_drawLaw keyType valueEvidence other).symm
  exact TableLatent.mem_law keyType valueEvidence (F.tableBody_safe keyType) F.drawProb
    (tableGet keyType) (statistic, ()) (other, ())
    fun at_ => (F.tableBody_apply keyType (at_, (statistic, ()))).trans (by
      rw [tableGet_apply, tableGet_apply, same at_])

theorem table_weightAt_congr {statistic other : (space (TableStat key stat value)).Carrier}
    (same : ∀ at_, tableCell keyType statistic at_ = tableCell keyType other at_)
    (at_ : (space key).Carrier) (observation : (space obs).Carrier) :
    (F.table keyType valueEvidence).weightAt (at_, observation) statistic =
      (F.table keyType valueEvidence).weightAt (at_, observation) other := by
  rw [table_weightAt, table_weightAt, tableGet_apply, tableGet_apply, same at_]

theorem table_moveAt_congr {statistic other : (space (TableStat key stat value)).Carrier}
    (same : ∀ at_, tableCell keyType statistic at_ = tableCell keyType other at_)
    (at_ : (space key).Carrier) (observation : (space obs).Carrier) (k : (space key).Carrier) :
    tableCell keyType
        ((F.table keyType valueEvidence).moveAt (at_, observation) statistic) k =
      tableCell keyType
        ((F.table keyType valueEvidence).moveAt (at_, observation) other) k := by
  rw [table_moveAt, table_moveAt, tableGet_apply, tableGet_apply, same at_]
  by_cases here : k = at_
  · rw [here, tableCell_write_same, tableCell_write_same]
  · rw [tableCell_write_other _ _ _ _ _ here, tableCell_write_other _ _ _ _ _ here]
    exact same k

omit [DecidableEq (space key).Carrier] in
theorem table_absorbs (absorbs : F.Absorbs) :
    (F.table keyType valueEvidence).Absorbs := by
  classical
  rintro statistic ⟨at_, observation⟩
  rw [table_likelihoodAt, table_drawLaw, table_weightAt, table_moveAt, table_drawLaw,
    ← tableNext_apply keyType]
  exact TableLatent.table_absorb keyType valueEvidence F.drawProb (tableGet keyType)
    (RePPL.Ch.MemScope.Cache.keyEquality keyType) at_
    (statistic, ()) (tableNext keyType at_ statistic)
    (tableGet_next_same keyType at_ statistic)
    (fun k c different => tableGet_next_other keyType at_ statistic k c different)
    (F.likelihoodValue observation) (F.weightValue observation) (F.moveAt observation)
    (fun inner => absorbs inner observation)

omit [DecidableEq (space key).Carrier] in
theorem table_absorbs_sequence (absorbs : F.Absorbs)
    (pairs : List (space (.product key obs)).Carrier) (statistic : (space (TableStat key stat value)).Carrier) :
    SFinite.weight ((F.table keyType valueEvidence).likelihoodsAt pairs)
        ((F.table keyType valueEvidence).drawLaw statistic) =
      SFinite.scale _ ((F.table keyType valueEvidence).evidenceOver pairs statistic,
        (F.table keyType valueEvidence).drawLaw
          ((F.table keyType valueEvidence).movesAt pairs statistic)) :=
  (F.table keyType valueEvidence).absorbs_sequence
    (F.table_absorbs keyType valueEvidence absorbs) pairs statistic

end RePPL.Inference.Marginal.CellFamily
