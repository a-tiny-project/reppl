module

public import RePPL.Inference.Marginal.Frame.Swap
public import RePPL.Inference.Marginal.Frame.ForceAt
public import RePPL.Inference.Marginal.Frame.Exchange

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Front

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.ForceAt (without dropAt dropUnder insertAt lookup_insert_drop)
open RePPL.Inference.Marginal.Frame.Extend (bind_law_cons)

variable {Γ Γ₀ Δ Δ₀ : Ctx} {A B V W : Ty} {g h : Grade}

def frontAt : (L : Ctx) → (index : Var L V) → Renaming (L ++ Δ) ((V :: without L index) ++ Δ)
  | _ :: _, .head, _, boundVar => boundVar
  | _ :: _, .tail _, _, .head => .tail .head
  | _ :: L, .tail index, _, .tail boundVar => insertSecond _ (frontAt L index boundVar)

theorem lookup_insertSecond {X : Ctx} (residual : (environment Δ).Carrier) :
    ∀ {ty : Ty} (image : Var ((V :: X) ++ Δ) ty) (latent : (environment (V :: W :: X)).Carrier),
      Space.Types.lookup (insertSecond W image) (joinOf (Γ₀ := Δ) (V :: W :: X) (latent, residual)) =
        Space.Types.lookup image (joinOf (Γ₀ := Δ) (V :: X) ((latent.1, latent.2.2), residual))
  | _, .head, _ => rfl
  | _, .tail _, _ => rfl

theorem lookup_frontAt (residual : (environment Δ).Carrier) :
    (L : Ctx) → (index : Var L V) → (latent : (environment (V :: without L index)).Carrier) →
    ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
      Space.Types.lookup (frontAt L index boundVar)
          (joinOf (Γ₀ := Δ) (V :: without L index) (latent, residual)) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (insertAt L index latent, residual))
  | _ :: _, .head, _, _, _ => rfl
  | _ :: _, .tail _, _, _, .head => rfl
  | _ :: L, .tail index, latent, _, .tail boundVar =>
      (lookup_insertSecond residual (frontAt L index boundVar) latent).trans
        (lookup_frontAt residual L index (latent.1, latent.2.2) boundVar)

inductive Cells.Fronted : {L : Ctx} → Cells Δ L → (index : Var L V) →
    Cell Δ (without L index) V → Cells Δ (without L index) → Prop
  | head {L : Ctx} {moved : Cell Δ L V} {rest : Cells Δ L} :
      Cells.Fronted (.cons moved rest) .head moved rest
  | tail {W : Ty} {L : Ctx} {cell : Cell Δ L W} {rest : Cells Δ L} {index : Var L V}
      {moved : Cell Δ (without L index) V} {rest' : Cells Δ (without L index)}
      {statistic : Val (cell.param :: without L index) cell.stat}
      (drops : PartialRenaming.renameOption cell.statistic (dropUnder L index) = some statistic)
      (statisticSafe : Safe statistic Measure.Set.univ) :
      Cells.Fronted rest index moved rest' →
        Cells.Fronted (.cons cell rest) (.tail index) (Swap.beside W moved)
          (.cons ⟨cell.stat, cell.family, cell.param, cell.place, statistic⟩ rest')

theorem Cells.Fronted.defined {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {moved : Cell Δ (without L index) V} {cells' : Cells Δ (without L index)}
    (fronted : Cells.Fronted cells index moved cells') :
    cells.Defined → (Cells.cons moved cells').Defined := by
  induction fronted with
  | head => exact id
  | tail _ statisticSafe _ inner =>
      exact fun safe => ⟨(inner safe.2.2).1, Safe.rename _ _ (inner safe.2.2).2.1, safe.1, statisticSafe,
        (inner safe.2.2).2.2⟩

theorem kernel_dropped {L : Ctx} {index : Var L V} (cell : Cell Δ L W)
    {statistic : Val (cell.param :: without L index) cell.stat}
    (drops : PartialRenaming.renameOption cell.statistic (dropUnder L index) = some statistic)
    (placeSafe : Safe cell.place Measure.Set.univ) (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (droppedSafe : Safe statistic Measure.Set.univ) (residual : (environment Δ).Carrier)
    (value : (space V).Carrier) (latent : (environment (without L index)).Carrier) :
    (⟨cell.stat, cell.family, cell.param, cell.place, statistic⟩ : Cell Δ (without L index) W).kernel
        placeSafe droppedSafe (residual, latent) =
      cell.kernel placeSafe statisticSafe (residual, insertAt L index (value, latent)) := by
  refine congrArg (fun point => law cell.family.draw cell.family.drawSafe (point, ()))
    (Safe.PartialRenaming.meaning_at cell.statistic _ (dropUnder L index) drops statisticSafe
      droppedSafe (Safe.Meaning.meaning cell.place placeSafe residual, insertAt L index (value, latent))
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

theorem Cells.Fronted.law {X : Space.{0, 0} SFinite.realSource} {L : Ctx} {cells : Cells Δ L}
    {index : Var L V} {moved : Cell Δ (without L index) V} {cells' : Cells Δ (without L index)}
    (fronted : Cells.Fronted cells index moved cells') :
    ∀ (safe : cells.Defined) (safe' : (Cells.cons moved cells').Defined)
      (residual : (environment Δ).Carrier) (kernel : Hom (environment L) (SFinite.object X)),
      SFinite.bind (cells.law safe residual) kernel =
        SFinite.bind ((Cells.cons moved cells').law safe' residual)
          (Hom.comp kernel (insertAt L index)) := by
  induction fronted with
  | head => exact fun _ _ _ _ => SFinite.bind_congr rfl fun _ => rfl
  | @tail W L cell rest index moved rest' statistic drops droppedSafe restFronted inner =>
      intro safe safe' residual kernel
      have movedSafe := restFronted.defined safe.2.2
      refine (bind_law_cons _ _ safe residual kernel).trans ?_
      refine (inner safe.2.2 movedSafe residual _).trans ?_
      refine (bind_law_cons _ _ movedSafe residual _).trans ?_
      refine Eq.trans ?_ (bind_law_cons _ _ safe' residual _).symm
      refine Eq.trans ?_ (bind_law_cons _ _ safe'.2.2 residual _).symm
      refine SFinite.bind_congr rfl fun latent => ?_
      refine (SFinite.bindContext_apply _ _ _).trans (Eq.trans ?_ (SFinite.bindContext_apply _ _ _).symm)
      let drawMoved : SFinite.Law (space V) := moved.kernel movedSafe.1 movedSafe.2.1 (residual, latent)
      let drawCell : SFinite.Law (space W) :=
        Cell.kernel (⟨cell.stat, cell.family, cell.param, cell.place, statistic⟩ :
          Cell Δ (without L index) W) safe.1 droppedSafe (residual, latent)
      let family : Hom (Space.product (space V) (space W)) (SFinite.object X) :=
        Hom.comp kernel (Hom.comp (insertAt (W :: L) (.tail index))
          (Space.pair (Space.first _ _) (Space.pair (Space.second _ _) (Hom.constant _ _ latent))))
      refine Eq.trans ?_ ((SFinite.bind_comm drawMoved drawCell family).trans ?_)
      · refine SFinite.bind_congr rfl fun value => ?_
        show SFinite.bindContext _ _ (insertAt L index (value, latent)) = SFinite.bindContext _ _ value
        refine (SFinite.bindContext_apply _ _ _).trans (Eq.trans ?_ (SFinite.bindContext_apply _ _ _).symm)
        exact SFinite.bind_congr
          (kernel_dropped cell drops safe.1 safe.2.1 droppedSafe residual value latent).symm fun _ => rfl
      · refine SFinite.bind_congr rfl fun value => ?_
        show _ = SFinite.bindContext
          (Hom.comp ((Swap.beside W moved).kernel safe'.1 safe'.2.1)
            (Space.pair (Hom.constant _ _ residual) (Hom.identity _)))
          (Hom.comp (Hom.comp kernel (insertAt (W :: L) (.tail index))) (Space.swap _ _)) (value, latent)
        refine (SFinite.bindContext_apply _ _ _).trans (Eq.trans ?_ (SFinite.bindContext_apply _ _ _).symm)
        exact SFinite.bind_congr
          (Swap.beside_kernel W moved movedSafe.1 movedSafe.2.1 safe'.2.1 residual value latent).symm
          fun _ => rfl

theorem Cells.Fronted.same {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {moved : Cell Δ (without L index) V} {cells' : Cells Δ (without L index)}
    (fronted : Cells.Fronted cells index moved cells') {reads : Reads Δ L Γ} :
    Frame.Same ⟨L, cells, reads⟩
      ⟨V :: without L index, .cons moved cells', reads.rename (frontAt L index) id⟩ := fun safe => by
  have safe' : Frame.Defined
      ⟨V :: without L index, .cons moved cells', reads.rename (frontAt L index) id⟩ :=
    ⟨fronted.defined safe.cells, Reads.safe_rename (frontAt L index) id reads safe.reads⟩
  refine ⟨safe', fun residual => ?_⟩
  rw [Drawn.entry_apply, Drawn.entry_apply]
  refine (fronted.law safe.cells safe'.cells residual _).trans
    (SFinite.bind_congr rfl fun latent => ?_)
  show SFinite.pure (environment Γ) _ = SFinite.pure (environment Γ) _
  exact congrArg (SFinite.pure (environment Γ))
    (Reads.env_rename (frontAt L index) id latent residual (insertAt L index latent) residual
      (lookup_frontAt residual L index latent) (fun _ => rfl) reads safe.reads safe'.reads).symm

/-- Search for a fronting: the cell is newest, or the newest cell does not
read it and the rest front it. -/
syntax "fronted_cells" : tactic

macro_rules
  | `(tactic| fronted_cells) => `(tactic| first
      | exact Cells.Fronted.head
      | (apply Cells.Fronted.tail
         case drops => rfl
         case statisticSafe => first | exact Safe.var _ | value_safe
         fronted_cells))

example {stat : Ty} (F G H : DrawFamily stat V) (first second third : Val Δ stat) :
    Cells.Fronted
      (.cons (Cell.root F first) (.cons (Cell.root G second) (.cons (Cell.root H third) .nil)) :
        Cells Δ [V, V, V])
      (.tail (.tail .head)) (Swap.beside V (Swap.beside V (Cell.root H third)))
      (.cons (Cell.root F first) (.cons (Cell.root G second) .nil)) := by
  fronted_cells

end RePPL.Inference.Marginal.Frame.Front
