module

public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Δ : Ctx}

inductive Thin : Ctx → Ctx → Type
  | nil : Thin [] []
  | keep {A : Ty} {L' L : Ctx} : Thin L' L → Thin (A :: L') (A :: L)
  | drop {A : Ty} {L' L : Ctx} : Thin L' L → Thin L' (A :: L)

namespace Thin

def id : (L : Ctx) → Thin L L
  | [] => .nil
  | _ :: L => .keep (id L)

def ofSuffix : {L' L : Ctx} → Suffix L' L → Thin L' L
  | L', _, .refl => id L'
  | _, _, .cons ending => .drop (ofSuffix ending)

def var : {L' L : Ctx} → Thin L' L → Renaming L' L
  | _, _, .nil, _, boundVar => nomatch boundVar
  | _, _, .keep _, _, .head => .head
  | _, _, .keep kept, _, .tail boundVar => .tail (kept.var boundVar)
  | _, _, .drop kept, _, boundVar => .tail (kept.var boundVar)

noncomputable def env : {L' L : Ctx} → Thin L' L → Hom (environment L) (environment L')
  | _, _, .nil => Hom.identity _
  | _, _, .keep kept => Space.productMap (Hom.identity _) kept.env
  | _, _, .drop kept => Hom.comp kept.env (Space.second _ _)

theorem lookup_env : {L' L : Ctx} → (kept : Thin L' L) → {ty : Ty} → (boundVar : Var L' ty) →
    (point : (environment L).Carrier) →
    Space.Types.lookup (kept.var boundVar) point = Space.Types.lookup boundVar (kept.env point)
  | _, _, .nil, _, boundVar, _ => nomatch boundVar
  | _, _, .keep _, _, .head, _ => rfl
  | _, _, .keep kept, _, .tail boundVar, point => lookup_env kept boundVar point.2
  | _, _, .drop kept, _, boundVar, point => lookup_env kept boundVar point.2

theorem env_id : (L : Ctx) → (point : (environment L).Carrier) → (id L).env point = point
  | [], _ => rfl
  | _ :: L, point => congrArg (Prod.mk point.1) (env_id L point.2)

theorem var_id : (L : Ctx) → {ty : Ty} → (boundVar : Var L ty) → (id L).var boundVar = boundVar
  | _ :: _, _, .head => rfl
  | _ :: L, _, .tail boundVar => congrArg Var.tail (var_id L boundVar)

theorem lift_id (L : Ctx) {param : Ty} :
    (Renaming.lift (bound := param) (id L).var : Renaming (param :: L) (param :: L)) =
      (@Renaming.id (param :: L) : Renaming (param :: L) (param :: L)) := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact congrArg Var.tail (var_id L boundVar)

end Thin

inductive Cells.Selected : {L' L : Ctx} → Thin L' L → Cells Δ L → Cells Δ L' → Prop
  | nil : Cells.Selected .nil .nil .nil
  | keep {V stat param : Ty} {L' L : Ctx} {kept : Thin L' L} {family : DrawFamily stat V}
      {place : Val Δ param} {statistic : Val (param :: L) stat}
      {statistic' : Val (param :: L') stat} {rest : Cells Δ L} {rest' : Cells Δ L'} :
      Cells.Selected kept rest rest' → statistic'.rename (Renaming.lift kept.var) = statistic →
        Cells.Selected (.keep kept) (.cons ⟨stat, family, param, place, statistic⟩ rest)
          (.cons ⟨stat, family, param, place, statistic'⟩ rest')
  | drop {V : Ty} {L' L : Ctx} {kept : Thin L' L} {cell : Cell Δ L V} {rest : Cells Δ L}
      {rest' : Cells Δ L'} :
      Cells.Selected kept rest rest' → Cells.Selected (.drop kept) (.cons cell rest) rest'

theorem Cells.selected_id : {L : Ctx} → (cells : Cells Δ L) → Cells.Selected (Thin.id L) cells cells
  | _, .nil => .nil
  | _, .cons _ rest =>
      .keep (selected_id rest) ((congrArg _ (Thin.lift_id _)).trans (Phrase.rename_id _))

theorem Cell.kernel_select {V stat param : Ty} {L' L : Ctx} (kept : Thin L' L)
    (family : DrawFamily stat V) (place : Val Δ param) (statistic' : Val (param :: L') stat)
    (placeSafe : Safe place Measure.Set.univ)
    (statisticSafe : Safe (statistic'.rename (Renaming.lift kept.var)) Measure.Set.univ)
    (statisticSafe' : Safe statistic' Measure.Set.univ)
    (residual : (environment Δ).Carrier) (latent : (environment L).Carrier) :
    (⟨stat, family, param, place, statistic'.rename (Renaming.lift kept.var)⟩ : Cell Δ L V).kernel
        placeSafe statisticSafe (residual, latent) =
      (⟨stat, family, param, place, statistic'⟩ : Cell Δ L' V).kernel placeSafe statisticSafe'
        (residual, kept.env latent) := by
  rw [Cell.kernel_apply, Cell.kernel_apply]
  refine congrArg (fun point => law family.draw family.drawSafe (point, ())) ?_
  refine Safe.Meaning.rename_at statistic' statisticSafe' (Renaming.lift kept.var) statisticSafe _ _ ?_
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact Thin.lookup_env kept boundVar latent

theorem extend_unit_comp {X Y Z : Space.{0, 0} SFinite.realSource} (kernel : Hom Y (SFinite.object Z))
    (map : Hom X Y) :
    Hom.comp (SFinite.extend kernel) (Hom.comp (SFinite.unit Y) map) = Hom.comp kernel map := by
  show Hom.comp (Hom.comp (SFinite.extend kernel) (SFinite.unit Y)) map = _
  rw [SFinite.extend_unit_left]

theorem Cells.law_select {L' L : Ctx} {kept : Thin L' L} {cells : Cells Δ L} {cells' : Cells Δ L'}
    (selected : Cells.Selected kept cells cells') :
    ∀ (safe : cells.Defined) (safe' : cells'.Defined) (point : (environment Δ).Carrier),
      SFinite.bind (cells.law safe point) (Hom.comp (SFinite.unit _) kept.env) =
        cells'.law safe' point := by
  induction selected with
  | nil => intro _ _ _; exact SFinite.bind_unit _
  | @keep V stat param L' L kept family place statistic statistic' rest rest' _ same induction =>
      subst same
      intro safe safe' point
      show SFinite.bind (SFinite.bindContext _ _ point) _ = SFinite.bindContext _ _ point
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply, ← induction safe.2.2 safe'.2.2 point,
        SFinite.bind_assoc, SFinite.bind_assoc, extend_unit_comp]
      refine SFinite.bind_congr rfl fun latent => ?_
      show SFinite.bind (SFinite.bindContext (Cell.kernel _ safe.1 safe.2.1) _ (point, latent))
          (Hom.comp (SFinite.unit _) (Thin.keep kept).env) =
        SFinite.bindContext (Cell.kernel _ safe'.1 safe'.2.1) _ (point, kept.env latent)
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc,
        Cell.kernel_select kept family place statistic' safe.1 safe.2.1 safe'.2.1 point latent]
      refine SFinite.bind_congr rfl fun value => ?_
      exact SFinite.pure_bind _ _
  | @drop V L' L kept cell rest rest' _ induction =>
      intro safe safe' point
      refine Eq.trans ?_ (induction safe.2.2 safe' point)
      show SFinite.bind (SFinite.bindContext _ _ point) _ = _
      rw [SFinite.bindContext_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun latent => ?_
      show SFinite.bind (SFinite.bindContext (cell.kernel safe.1 safe.2.1) _ (point, latent)) _ =
        SFinite.pure _ (kept.env latent)
      rw [SFinite.bindContext_apply, SFinite.bind_assoc]
      have mass : SFinite.mass (space V) (cell.kernel safe.1 safe.2.1 (point, latent)) =
          Real.ENNReal.one := law_mass _ _ _
      refine (SFinite.bind_congr rfl fun value => ?_ :
        _ = SFinite.bind (cell.kernel safe.1 safe.2.1 (point, latent))
          (Hom.constant _ _ (SFinite.pure _ (kept.env latent)))).trans ?_
      · exact SFinite.pure_bind _ _
      · rw [SFinite.bind_const, mass, SFinite.scale_one]

end RePPL.Inference.Marginal.Frame
