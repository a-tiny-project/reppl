module

import RePPL.Ch.Surface
public import RePPL.Inference.Marginal.CellCode

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.CellFamily

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal.CellCode

variable {stat value obs : Ty}

variable (F : CellFamily stat value obs)

abbrev atPayload : Substitution [stat] [stat, .sum stat value] :=
  (Assignment.cons (.var .head) .nil).substitution

abbrev storeDraw : Code [.sum stat value] .prob value :=
  ch% cell ⊢
    match cell with
    | inl statistic => F.draw statistic
    | inr stored => pure stored

theorem storeDraw_safe : Safe F.storeDraw Measure.Set.univ :=
  Safe.sumCases (Safe.var _)
    (Safe.safe_restrict _ (fun _ _ => trivial) (F.call_safe (atPayload (value := value)) (Safe.var _)))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))

noncomputable def store : CellFamily (.sum stat value) value obs where
  draw := F.storeDraw
  drawSafe := F.storeDraw_safe
  likelihood := F.likelihood
  weight := F.cellWeight
  move := F.cellMove
  likelihoodSafe := F.likelihoodSafe
  weightSafe := F.cellWeight_safe
  moveSafe := F.cellMove_safe

theorem store_likelihood : F.store.likelihood = F.likelihood := rfl

theorem store_drawLaw_inl (statistic : (space stat).Carrier) :
    F.store.drawLaw (Sum.inl statistic) = F.drawLaw statistic := by
  show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning F.storeDraw F.storeDraw_safe
      ((Sum.inl statistic : (space (.sum stat value)).Carrier), ())) = _
  erw [Safe.Meaning.sumCases_everywhere _ _ _ _ (Safe.var _) (F.call_safe (atPayload (value := value)) (Safe.var _))
    (Safe.ret (Safe.var _)), Space.Operations.sumCases_apply, Safe.Values.var_apply]
  refine congrArg (Space.Monad.Laws.embed .prob _)
    ((F.draw_subst (atPayload (value := value)) (fun | .head => Safe.var _) _ _).trans ?_)
  exact congrArg (fun point => Safe.Meaning.meaning F.draw F.drawSafe (point, ()))
    (Safe.Values.var_apply Var.head (Safe.var _) _)

theorem store_drawLaw_inr (latent : (space value).Carrier) :
    F.store.drawLaw (Sum.inr latent) = SFinite.pure _ latent := by
  show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning F.storeDraw F.storeDraw_safe
      ((Sum.inr latent : (space (.sum stat value)).Carrier), ())) = _
  erw [Safe.Meaning.sumCases_everywhere _ _ _ _ (Safe.var _) (F.call_safe (atPayload (value := value)) (Safe.var _))
    (Safe.ret (Safe.var _)), Space.Operations.sumCases_apply, Safe.Values.var_apply]
  exact (ret_embed (Phrase.var .head) _ (Safe.var _) _).trans
    (congrArg (SFinite.pure _) (Safe.Values.var_apply Var.head (Safe.var _) _))

theorem store_absorbs (absorbs : F.Absorbs) : F.store.Absorbs := fun cell observation => by
  have weighs : F.store.weightAt observation cell =
      Space.copair (F.weightAt observation) (F.likelihoodAt observation) cell :=
    F.cellWeight_apply cell observation
  have moves : F.store.moveAt observation cell =
      Space.copair (Hom.comp (Space.inl _ _) (F.moveAt observation)) (Space.inr _ _) cell :=
    F.cellMove_apply cell observation
  rw [weighs, moves]
  cases cell with
  | inl statistic =>
    show SFinite.weight (F.likelihoodAt observation) (F.store.drawLaw (Sum.inl statistic)) =
      SFinite.scale _ (F.weightAt observation statistic,
        F.store.drawLaw (Sum.inl (F.moveAt observation statistic)))
    rw [store_drawLaw_inl, store_drawLaw_inl]
    exact absorbs statistic observation
  | inr latent =>
    show SFinite.weight (F.likelihoodAt observation) (F.store.drawLaw (Sum.inr latent)) =
      SFinite.scale _ (F.likelihoodAt observation latent, F.store.drawLaw (Sum.inr latent))
    rw [store_drawLaw_inr]
    exact SFinite.weight_pure _ _

end RePPL.Inference.Marginal.CellFamily
