module

public import RePPL.Inference.Marginal.Frame.Extend
public import RePPL.Inference.Marginal.Frame.Call
public import RePPL.Inference.Marginal.Frame.Tactic
public import RePPL.Ch.Meaning.Safe.PartialRenaming

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.ForceAt

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Extend (drawn_cells law_cons root_kernel unit_apply extend_apply)

variable {Γ Γ₀ Δ Δ₀ : Ctx} {A B V W : Ty} {g h : Grade}

def without : (L : Ctx) → Var L V → Ctx
  | _ :: L, .head => L
  | W :: _, .tail index => W :: without _ index

def dropAt : (L : Ctx) → (index : Var L V) → PartialRenaming L (without L index)
  | _ :: _, .head, _, .head => none
  | _ :: _, .head, _, .tail boundVar => some boundVar
  | _ :: _, .tail _, _, .head => some .head
  | _ :: L, .tail index, _, .tail boundVar => (dropAt L index boundVar).map Var.tail

def forcedAt : (L : Ctx) → (index : Var L V) → Renaming (L ++ Δ) (without L index ++ (V :: Δ))
  | _ :: L, .head, _, .head => inBack L .head
  | _ :: L, .head, _, .tail boundVar => underFront (Renaming.weaken V) L boundVar
  | _ :: _, .tail _, _, .head => .head
  | _ :: L, .tail index, _, .tail boundVar => .tail (forcedAt L index boundVar)

def Reads.forcedAt {L : Ctx} (index : Var L V) (reads : Reads Δ L Γ) : Reads (V :: Δ) (without L index) Γ :=
  reads.rename (Δ' := V :: Δ) (L' := without L index) (ForceAt.forcedAt L index) .cons

noncomputable def insertAt : (L : Ctx) → (index : Var L V) →
    Hom (Space.product (space V) (environment (without L index))) (environment L)
  | _ :: _, .head => Hom.identity _
  | _ :: L, .tail index =>
      Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
        (Hom.comp (insertAt L index) (Space.productMap (Hom.identity _) (Space.second _ _)))

theorem lookup_insert_self : (L : Ctx) → (index : Var L V) → (value : (space V).Carrier) →
    (latent : (environment (without L index)).Carrier) →
    Space.Types.lookup index (insertAt L index (value, latent)) = value
  | _ :: _, .head, _, _ => rfl
  | _ :: L, .tail index, value, latent => lookup_insert_self L index value latent.2

theorem lookup_insert_drop : (L : Ctx) → (index : Var L V) → (value : (space V).Carrier) →
    (latent : (environment (without L index)).Carrier) →
    ∀ {ty : Ty} (boundVar : Var L ty) (image : Var (without L index) ty),
      dropAt L index boundVar = some image →
        Space.Types.lookup boundVar (insertAt L index (value, latent)) = Space.Types.lookup image latent
  | _ :: _, .head, _, _, _, .head, _, found => by cases found
  | _ :: _, .head, _, _, _, .tail _, _, found => by cases found; rfl
  | _ :: _, .tail _, _, _, _, .head, _, found => by cases found; rfl
  | _ :: L, .tail index, value, latent, _, .tail boundVar, image, found => by
      cases dropped : dropAt L index boundVar with
      | none =>
          simp only [dropAt, dropped] at found
          cases found
      | some inner =>
          simp only [dropAt, dropped] at found
          cases found
          exact lookup_insert_drop L index value latent.2 boundVar inner dropped

theorem lookup_forcedAt (value : (space V).Carrier) (residual : (environment Δ).Carrier) :
    (L : Ctx) → (index : Var L V) → (latent : (environment (without L index)).Carrier) →
    ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
      Space.Types.lookup (forcedAt L index boundVar)
          (joinOf (Γ₀ := V :: Δ) (without L index) (latent, (value, residual))) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (insertAt L index (value, latent), residual))
  | _ :: L, .head, latent, _, .head => (lookup_inBack L .head _).trans
      (congrArg (Space.Types.lookup (Var.head : Var (V :: Δ) V))
        (backOf_joinOf (Γ₀ := V :: Δ) L latent (value, residual)))
  | _ :: L, .head, latent, _, .tail boundVar =>
      lookup_underFront (Renaming.weaken V) (value, residual) residual (fun _ => rfl) L latent boundVar
  | _ :: _, .tail _, _, _, .head => rfl
  | _ :: L, .tail index, latent, _, .tail boundVar => lookup_forcedAt value residual L index latent.2 boundVar

theorem swap_read {P C X : Space.{0, 0} SFinite.realSource} (prior : SFinite.Law P)
    (cells : SFinite.Law C) (read : Hom (Space.product P C) X)
    (left : Hom C (SFinite.object X)) (right : Hom P (SFinite.object X))
    (drawsLeft : ∀ latent, left latent =
      SFinite.bind prior (Hom.comp (SFinite.unit _)
        (Hom.comp read (Space.pair (Hom.identity _) (Hom.constant _ _ latent)))))
    (drawsRight : ∀ value, right value =
      SFinite.bind cells (Hom.comp (SFinite.unit _)
        (Hom.comp read (Space.pair (Hom.constant _ _ value) (Hom.identity _))))) :
    SFinite.bind cells left = SFinite.bind prior right := by
  have first : SFinite.bind cells left = SFinite.bind cells
      (SFinite.bindContext (Hom.constant C (SFinite.object P) prior)
        (Hom.comp (SFinite.unit _) (Hom.comp read (Space.swap C P)))) := by
    refine SFinite.bind_congr rfl fun latent => ?_
    rw [drawsLeft, SFinite.bindContext_apply]
    rfl
  rw [first, SFinite.bind_comm]
  refine SFinite.bind_congr rfl fun value => ?_
  rw [drawsRight, SFinite.bindContext_apply]
  rfl

abbrev drawAt {stat : Ty} (F : DrawFamily stat V) (place : Val Δ stat) : Code Δ .prob V :=
  F.draw.subst fun | .head => place

theorem forced_draw {stat : Ty} (F : DrawFamily stat V) (place : Val Δ stat)
    (placeSafe : Safe place Measure.Set.univ)
    (drawSafe : Safe (F.draw.subst fun | .head => place) Measure.Set.univ)
    (residual : (environment Δ).Carrier) :
    law (F.draw.subst fun | .head => place) drawSafe residual =
      F.drawLaw (Safe.Meaning.meaning place placeSafe residual) := by
  refine congrArg (Space.Monad.Laws.embed .prob (space V))
    (Safe.Meaning.subst_at F.draw F.drawSafe _ (fun | .head => placeSafe) _ _ _ fun | .head => ?_)
  rfl

def dropUnder {P : Ty} (L : Ctx) (index : Var L V) : PartialRenaming (P :: L) (P :: without L index)
  | _, .head => some .head
  | _, .tail boundVar => (dropAt L index boundVar).map .tail

def forcedVar {P : Ty} : (L : Ctx) → (index : Var L V) → {ty : Ty} → Var L ty →
    Val (.product P V :: without L index) ty
  | _ :: _, .head, _, .head => .projectSecond (.var .head)
  | _ :: _, .head, _, .tail boundVar => .var (.tail boundVar)
  | _ :: _, .tail _, _, .head => .var (.tail .head)
  | _ :: L, .tail index, _, .tail boundVar => (forcedVar L index boundVar).rename (insertSecond _)

def forcedImages {P : Ty} (L : Ctx) (index : Var L V) : Substitution (P :: L) (.product P V :: without L index)
  | _, .head => .projectFirst (.var .head)
  | _, .tail boundVar => forcedVar L index boundVar

theorem forcedVar_safe {P : Ty} : (L : Ctx) → (index : Var L V) → ∀ {ty : Ty} (boundVar : Var L ty),
    Safe (forcedVar (P := P) L index boundVar) Measure.Set.univ
  | _ :: _, .head, _, .head => Safe.projectSecond (Safe.var _)
  | _ :: _, .head, _, .tail _ => Safe.var _
  | _ :: _, .tail _, _, .head => Safe.var _
  | _ :: L, .tail index, _, .tail boundVar => Safe.rename _ _ (forcedVar_safe L index boundVar)

theorem forcedImages_safe {P : Ty} (L : Ctx) (index : Var L V) :
    ∀ {ty : Ty} (boundVar : Var (P :: L) ty), Safe (forcedImages L index boundVar) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail boundVar => forcedVar_safe L index boundVar

theorem forcedVar_meaning {P : Ty} (place : (space P).Carrier) (value : (space V).Carrier) :
    (L : Ctx) → (index : Var L V) → (latent : (environment (without L index)).Carrier) →
    ∀ {ty : Ty} (boundVar : Var L ty) (safe : Safe (forcedVar (P := P) L index boundVar) Measure.Set.univ),
      Safe.Meaning.meaning (forcedVar L index boundVar) safe ((place, value), latent) =
        Space.Types.lookup boundVar (insertAt L index (value, latent))
  | _ :: _, .head, _, _, .head, _ =>
      (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
        ((congrArg Prod.snd (Safe.Values.var_apply _ _ _)).trans rfl)
  | _ :: _, .head, _, _, .tail _, _ => Safe.Values.var_apply _ _ _
  | _ :: _, .tail _, _, _, .head, _ => Safe.Values.var_apply _ _ _
  | _ :: L, .tail index, latent, _, .tail boundVar, safe =>
      (Safe.Meaning.rename_at _ (forcedVar_safe L index boundVar) (insertSecond _) safe _
        ((place, value), latent.2) fun | .head => rfl | .tail _ => rfl).trans
        (forcedVar_meaning place value L index latent.2 boundVar _)

def pickAt : (L : Ctx) → (index : Var L V) → PartialRenaming L [V]
  | _ :: _, .head, _, .head => some .head
  | _ :: _, .head, _, .tail _ => none
  | _ :: _, .tail _, _, .head => none
  | _ :: L, .tail index, _, .tail boundVar => pickAt L index boundVar

def onlyAt {P : Ty} (L : Ctx) (index : Var L V) : PartialRenaming (P :: L) [P, V]
  | _, .head => some .head
  | _, .tail boundVar => (pickAt L index boundVar).map .tail

theorem renameOption_onlyAt_singleton {P : Ty} {j : Judgment} (phrase : Phrase [P, V] j) :
    PartialRenaming.renameOption phrase (onlyAt [V] .head) = some phrase := by
  have same : (onlyAt (P := P) [V] .head : PartialRenaming [P, V] [P, V]) =
      fun {_} boundVar => some boundVar := by
    funext _ boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        cases boundVar with
        | head => rfl
        | tail empty => cases empty
  rw [same]
  exact PartialRenaming.renameOption_identity phrase

theorem lookup_pickAt (value : (space V).Carrier) :
    (L : Ctx) → (index : Var L V) → (latent : (environment (without L index)).Carrier) →
    ∀ {ty : Ty} (boundVar : Var L ty) (image : Var [V] ty), pickAt L index boundVar = some image →
      Space.Types.lookup boundVar (insertAt L index (value, latent)) = Space.Types.lookup image (value, ())
  | _ :: _, .head, _, _, .head, _, found => by cases found; rfl
  | _ :: _, .head, _, _, .tail _, _, found => by cases found
  | _ :: _, .tail _, _, _, .head, _, found => by cases found
  | _ :: L, .tail index, latent, _, .tail boundVar, image, found =>
      lookup_pickAt value L index latent.2 boundVar image found

inductive Cell.Forced {L : Ctx} (index : Var L V) :
    Cell Δ L W → Cell (V :: Δ) (without L index) W → Prop
  | ignores {cell : Cell Δ L W} {statistic : Val (cell.param :: without L index) cell.stat}
      (drops : PartialRenaming.renameOption cell.statistic (dropUnder L index) = some statistic)
      (statisticSafe : Safe statistic Measure.Set.univ) :
      Cell.Forced index cell ⟨cell.stat, cell.family, cell.param, cell.place.weaken V, statistic⟩
  | settles {cell : Cell Δ L W} {statistic : Val [cell.param, V] cell.stat}
      (keeps : PartialRenaming.renameOption cell.statistic (onlyAt L index) = some statistic)
      (statisticSafe : Safe statistic Measure.Set.univ) :
      Cell.Forced index cell
        (Cell.root cell.family (statistic.subst (two (cell.place.weaken V) (.var .head))))
  | reads {cell : Cell Δ L W} :
      Cell.Forced index cell ⟨cell.stat, cell.family, .product cell.param V,
        .pair (cell.place.weaken V) (.var .head), cell.statistic.subst (forcedImages L index)⟩

inductive Cells.Forced {stat : Ty} (F : DrawFamily stat V) (place : Val Δ stat) :
    {L : Ctx} → Cells Δ L → (index : Var L V) → Cells (V :: Δ) (without L index) → Prop
  | head {L : Ctx} {rest : Cells Δ L} :
      Cells.Forced F place (.cons (Cell.root F place) rest) .head (rest.weaken V)
  | tail {W : Ty} {L : Ctx} {cell : Cell Δ L W} {rest : Cells Δ L} {index : Var L V}
      {cell' : Cell (V :: Δ) (without L index) W} {rest' : Cells (V :: Δ) (without L index)} :
      Cell.Forced index cell cell' → Cells.Forced F place rest index rest' →
        Cells.Forced F place (.cons cell rest) (.tail index) (.cons cell' rest')

variable {stat : Ty} {F : DrawFamily stat V} {place : Val Δ stat}

theorem Cell.Forced.defined {L : Ctx} {index : Var L V} {cell : Cell Δ L W}
    {cell' : Cell (V :: Δ) (without L index) W} (forced : Cell.Forced index cell cell')
    (placeSafe : Safe cell.place Measure.Set.univ) (statisticSafe : Safe cell.statistic Measure.Set.univ) :
    Safe cell'.place Measure.Set.univ ∧ Safe cell'.statistic Measure.Set.univ := by
  cases forced with
  | ignores _ forcedSafe => exact ⟨Safe.rename _ _ placeSafe, forcedSafe⟩
  | settles _ settledSafe =>
      exact ⟨Safe.subst _ _ (fun | .head => Safe.rename _ _ placeSafe | .tail .head => Safe.var _)
        settledSafe, Safe.var _⟩
  | reads =>
      exact ⟨Safe.pair (Safe.rename _ _ placeSafe) (Safe.var _),
        Safe.subst _ _ (forcedImages_safe L index) statisticSafe⟩

theorem Cell.Forced.kernel {L : Ctx} {index : Var L V} {cell : Cell Δ L W}
    {cell' : Cell (V :: Δ) (without L index) W} (forced : Cell.Forced index cell cell')
    (placeSafe : Safe cell.place Measure.Set.univ) (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (placeSafe' : Safe cell'.place Measure.Set.univ) (statisticSafe' : Safe cell'.statistic Measure.Set.univ)
    (value : (space V).Carrier) (residual : (environment Δ).Carrier)
    (latent : (environment (without L index)).Carrier) :
    cell'.kernel placeSafe' statisticSafe' ((value, residual), latent) =
      cell.kernel placeSafe statisticSafe (residual, insertAt L index (value, latent)) := by
  rw [Cell.kernel_apply, Cell.kernel_apply]
  cases forced with
  | @ignores statistic drops _ =>
      erw [Safe.Meaning.weaken cell.place placeSafe placeSafe' value residual]
      refine congrArg (fun point => law cell.family.draw cell.family.drawSafe (point, ()))
        (Safe.PartialRenaming.meaning_at cell.statistic _ (dropUnder L index) drops statisticSafe
          statisticSafe' (Safe.Meaning.meaning cell.place placeSafe residual, insertAt L index (value, latent))
          (Safe.Meaning.meaning cell.place placeSafe residual, latent) fun boundVar image found => ?_).symm
      cases boundVar with
      | head => cases found; rfl
      | tail boundVar =>
          cases dropped : dropAt L index boundVar with
          | none => simp only [dropUnder, dropped] at found; cases found
          | some inner =>
              simp only [dropUnder, dropped] at found
              cases found
              exact lookup_insert_drop L index value latent boundVar inner dropped
  | @settles statistic keeps settledSafe =>
      refine congrArg (fun point => law cell.family.draw cell.family.drawSafe (point, ()))
        (((Safe.Values.var_apply (context := cell.stat :: without L index) Var.head (Safe.var _)
            (Safe.Meaning.meaning (statistic.subst (two (cell.place.weaken V) (.var .head))) placeSafe'
              (value, residual), latent)).trans
          (Safe.Meaning.subst_at statistic settledSafe (two (cell.place.weaken V) (.var .head))
            (fun | .head => Safe.rename _ _ placeSafe | .tail .head => Safe.var _) placeSafe' (value, residual)
            (Safe.Meaning.meaning cell.place placeSafe residual, (value, ())) fun
            | .head => Safe.Meaning.weaken cell.place placeSafe _ value residual
            | .tail .head => Safe.Values.var_apply _ _ _)).trans
          (Safe.PartialRenaming.meaning_at cell.statistic _ (onlyAt L index) keeps statisticSafe settledSafe
            (Safe.Meaning.meaning cell.place placeSafe residual, insertAt L index (value, latent))
            (Safe.Meaning.meaning cell.place placeSafe residual, (value, ())) fun boundVar image found => ?_).symm)
      cases boundVar with
      | head => cases found; rfl
      | tail boundVar =>
          cases picked : pickAt L index boundVar with
          | none => simp only [onlyAt, picked] at found; cases found
          | some inner =>
              simp only [onlyAt, picked] at found
              cases found
              exact lookup_pickAt value L index latent boundVar inner picked
  | reads =>
      have paired : Safe.Meaning.meaning (Phrase.pair (cell.place.weaken V) (.var .head)) placeSafe'
          (value, residual) = (Safe.Meaning.meaning cell.place placeSafe residual, value) :=
        (Safe.Rules.pair_apply (context := V :: Δ) (cell.place.weaken V) (.var .head) _
          (Safe.rename cell.place (Renaming.weaken V) placeSafe) (Safe.var _) (value, residual)).trans
          (Prod.ext (Safe.Meaning.weaken cell.place placeSafe _ value residual) (Safe.Values.var_apply _ _ _))
      erw [paired]
      exact congrArg (fun point => law cell.family.draw cell.family.drawSafe (point, ()))
        (Safe.Meaning.subst_at cell.statistic statisticSafe (forcedImages L index) (forcedImages_safe L index)
          statisticSafe' _ (Safe.Meaning.meaning cell.place placeSafe residual, insertAt L index (value, latent))
          fun
          | .head => (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
              ((congrArg Prod.fst (Safe.Values.var_apply _ _ _)).trans rfl)
          | .tail boundVar => forcedVar_meaning _ value L index latent boundVar _)

theorem Cells.Forced.placeSafe {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {cells' : Cells (V :: Δ) (without L index)} (forced : Cells.Forced F place cells index cells') :
    cells.Defined → Safe place Measure.Set.univ := by
  induction forced with
  | head => exact fun safe => safe.1
  | tail _ _ inner => exact fun safe => inner safe.2.2

theorem Cells.Forced.defined {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {cells' : Cells (V :: Δ) (without L index)} (forced : Cells.Forced F place cells index cells') :
    cells.Defined → cells'.Defined := by
  induction forced with
  | @head L rest => exact fun safe => rest.safe_weaken V safe.2.2
  | tail cell _ inner =>
      exact fun safe => ⟨(cell.defined safe.1 safe.2.1).1, (cell.defined safe.1 safe.2.1).2, inner safe.2.2⟩

theorem Cells.Forced.law {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {cells' : Cells (V :: Δ) (without L index)} (forced : Cells.Forced F place cells index cells')
    (placeSafe : Safe place Measure.Set.univ) (residual : (environment Δ).Carrier) :
    ∀ (safe : cells.Defined) (safe' : cells'.Defined),
    cells.law safe residual =
      SFinite.bind (F.drawLaw (Safe.Meaning.meaning place placeSafe residual))
        (SFinite.bindContext
          (Hom.comp (cells'.law safe') (Space.pair (Hom.identity _) (Hom.constant _ _ residual)))
          (Hom.comp (SFinite.unit _) (insertAt L index))) := by
  induction forced with
  | @head L rest =>
      intro safe safe'
      rw [law_cons, SFinite.bindContext_apply]
      refine swap_read _ _ (Hom.identity _) _ _ (fun latent => ?_) fun value => ?_
      · rw [Space.curry_apply, SFinite.bindContext_apply]
        exact SFinite.bind_congr (root_kernel F place _ _ _ _ rfl) fun _ => rfl
      · rw [SFinite.bindContext_apply]
        exact SFinite.bind_congr (Cells.law_weaken V rest safe.2.2 safe' value residual) fun _ => rfl
  | @tail W L cell rest index cell' rest' cellForced _ inner =>
      intro safe safe'
      rw [law_cons, SFinite.bindContext_apply, inner safe.2.2 safe'.2.2, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun value => ?_
      rw [Hom.comp_apply, extend_apply, SFinite.bindContext_apply, SFinite.bindContext_apply, Hom.comp_apply,
        Hom.comp_apply]
      erw [law_cons]
      rw [SFinite.bindContext_apply, SFinite.bind_assoc]
      refine Eq.trans ?_ (SFinite.bind_assoc _ _ _).symm
      refine SFinite.bind_congr rfl fun latent => ?_
      erw [Hom.comp_apply, extend_apply, extend_apply, Space.curry_apply]
      simp only [← Hom.apply.eq_def]
      erw [Space.curry_apply, Hom.comp_apply, unit_apply, SFinite.pure_bind, Space.curry_apply, SFinite.bindContext_apply,
        SFinite.bindContext_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr (cellForced.kernel _ _ _ _ value residual latent).symm fun drawn => ?_
      erw [Hom.comp_apply, extend_apply, Space.curry_apply, Hom.comp_apply, unit_apply, SFinite.pure_bind]
      rfl

theorem env_forcedAt {L : Ctx} (index : Var L V) (reads : Reads Δ L Γ) (safe : reads.Defined)
    (forced : (Reads.forcedAt index reads).Defined) (latent : (environment (without L index)).Carrier)
    (value : (space V).Carrier) (residual : (environment Δ).Carrier) :
    (Reads.forcedAt index reads).env forced (latent, (value, residual)) =
      reads.env safe (insertAt L index (value, latent), residual) :=
  Reads.env_rename (Δ' := V :: Δ) (L' := without L index) (forcedAt L index) .cons latent (value, residual)
    (insertAt L index (value, latent)) residual (lookup_forcedAt value residual L index latent)
    (fun _ => rfl) reads safe forced

theorem forceAt_entry {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {cells' : Cells (V :: Δ) (without L index)} {reads : Reads Δ L Γ}
    (forcing : Cells.Forced F place cells index cells') (safe : Frame.Defined ⟨L, cells, reads⟩)
    (forcedSafe : Frame.Defined (⟨without L index, cells', Reads.forcedAt index reads⟩ : Frame (V :: Δ) Γ))
    (drawSafe : Safe (F.draw.subst fun | .head => place) Measure.Set.univ)
    (residual : (environment Δ).Carrier) :
    (Frame.drawn _ safe).entry residual =
      SFinite.bind (keepAll (F.draw.subst fun | .head => place) drawSafe residual)
        (Frame.drawn _ forcedSafe).entry := by
  have placeSafe := forcing.placeSafe safe.cells
  rw [kept_apply]
  erw [forced_draw F place placeSafe drawSafe residual]
  rw [SFinite.bind_assoc, Drawn.entry_apply, drawn_cells, forcing.law placeSafe residual safe.cells forcedSafe.cells, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  erw [Hom.comp_apply, extend_apply, SFinite.bindContext_apply, SFinite.bind_assoc, Hom.comp_apply,
    extend_apply, Hom.comp_apply]
  simp only [← Hom.apply.eq_def]
  erw [unit_apply, SFinite.pure_bind, Drawn.entry_apply, drawn_cells]
  refine SFinite.bind_congr rfl fun latent => ?_
  erw [Hom.comp_apply, extend_apply, Space.curry_apply, Hom.comp_apply, unit_apply, SFinite.pure_bind,
    Hom.comp_apply, Hom.comp_apply, unit_apply, unit_apply]
  exact congrArg (SFinite.pure _)
    (env_forcedAt index reads safe.reads forcedSafe.reads latent value residual).symm

structure Frame.Forces {h₀ : Grade} (b : Frame Δ Γ) (R₀ : Code Δ h₀ V) (b' : Frame (V :: Δ) Γ) : Prop where
  defined : b.Defined → b'.Defined
  drawSafe : b.Defined → Safe R₀ Measure.Set.univ
  entry : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier),
    (Frame.drawn b safe).entry residual =
      SFinite.bind (keepAll R₀ (drawSafe safe) residual) (Frame.drawn b' (defined safe)).entry

theorem Frame.Forces.of_split {h₀ : Grade} {L : Ctx} {cells : Cells Δ L} {reads : Reads Δ L Γ}
    {cells' : Cells (V :: Δ) L} {reads' : Reads (V :: Δ) L Γ} {R₀ : Code Δ h₀ V}
    (defined : Frame.Defined ⟨L, cells, reads⟩ → Frame.Defined ⟨L, cells', reads'⟩)
    (drawSafe : Frame.Defined ⟨L, cells, reads⟩ → Safe R₀ Measure.Set.univ)
    (part : Hom (Space.product (environment L) (environment Δ)) (environment (V :: Δ)))
    (splits : ∀ (safe : Frame.Defined ⟨L, cells, reads⟩) (residual : (environment Δ).Carrier),
      SFinite.bind (cells.law safe.cells residual)
          (Hom.comp (SFinite.unit _)
            (Space.pair (Hom.comp part (Space.pair (Hom.identity _) (Hom.constant _ _ residual)))
              (Hom.identity _))) =
        SFinite.bind (keepAll R₀ (drawSafe safe) residual)
          (SFinite.bindContext (cells'.law (defined safe).cells) (SFinite.unit _)))
    (agrees : ∀ (safe : Frame.Defined ⟨L, cells, reads⟩) (residual : (environment Δ).Carrier),
      SFinite.Concentrated (cells.law safe.cells residual) fun latent =>
        reads'.env (defined safe).reads (latent, part (latent, residual)) = reads.env safe.reads (latent, residual)) :
    Frame.Forces ⟨L, cells, reads⟩ R₀ ⟨L, cells', reads'⟩ :=
  ⟨defined, drawSafe, fun safe residual =>
    Drawn.realize (Frame.drawn (⟨L, cells, reads⟩ : Frame Δ Γ) safe)
      (Frame.drawn (⟨L, cells', reads'⟩ : Frame (V :: Δ) Γ) (defined safe)) part (keepAll R₀ (drawSafe safe)) residual
      (splits safe residual) (agrees safe residual)⟩

theorem J.force {h₀ : Grade} {b : Frame Δ Γ} {b' : Frame (V :: Δ) Γ} {R₀ : Code Δ h₀ V}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {M : Code Γ g A} {R : Code (V :: Δ) h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (forces : Frame.Forces b R₀ b') (forced : J sourceBase (.cons residualBase) b' M R after) :
    J sourceBase residualBase b M (Phrase.bind R₀ R) after := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨safe', marg⟩ := forced.holds (forces.defined safe)
  exact ⟨safe', Marg.force (forces.drawSafe safe) (marg.exit_congr fun _ _ => rfl)
    (fun residual _ => forces.entry safe residual)
    (fun _ _ => concentrated_of_forall fun _ => trivial) fun _ _ => trivial⟩

theorem Cells.Forced.forces {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {cells' : Cells (V :: Δ) (without L index)} {reads : Reads Δ L Γ}
    (forcing : Cells.Forced F place cells index cells') :
    Frame.Forces ⟨L, cells, reads⟩ (F.draw.subst fun | .head => place)
      ⟨without L index, cells', Reads.forcedAt index reads⟩ where
  defined safe := ⟨forcing.defined safe.cells, Reads.safe_rename _ _ reads safe.reads⟩
  drawSafe safe := Safe.subst _ _ (fun | .head => forcing.placeSafe safe.cells) F.drawSafe
  entry safe residual := forceAt_entry forcing safe _ _ residual

syntax "ignores_two_search" : tactic

macro_rules
  | `(tactic| ignores_two_search) => `(tactic| first
      | (apply Call.ignores_two; ignores_two_search; ignores_two_search)
      | (apply Call.ignores_subst_two; ignores_two_search; ignores_two_search)
      | (apply Call.ignores_rename_two; ignores_two_search; ignores_two_search)
      | rfl)

/-- Search for the cells after the root cell at an index is drawn. Each cell
newer than it ignores the draw, settles on it, or reads it. -/
syntax "forced_cells" : tactic

macro_rules
  | `(tactic| forced_cells) => `(tactic| first
      | exact Cells.Forced.head
      | (apply Cells.Forced.tail
         · first
             | exact Cell.Forced.ignores (statistic := .var .head) rfl (Safe.var _)
             | exact Cell.Forced.settles (renameOption_onlyAt_singleton _) (by value_safe)
             | (apply Cell.Forced.settles;
                (case keeps => (apply Call.ignores_two; ignores_two_search; ignores_two_search));
                (case statisticSafe => value_safe))
             | exact Cell.Forced.settles rfl (by value_safe)
             | exact Cell.Forced.ignores rfl (by value_safe)
             | exact Cell.Forced.reads
         · forced_cells))

end RePPL.Inference.Marginal.Frame.ForceAt
