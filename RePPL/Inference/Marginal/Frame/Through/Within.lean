module

public import RePPL.Inference.Marginal.Frame.Through
public import RePPL.Inference.Marginal.Frame.Extend

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Through

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Through RePPL.Inference.Marginal.Frame.Pack
open RePPL.Inference.Marginal.Frame.Absorb (bind_scale_constant)
open RePPL.Inference.Marginal.Frame.Extend (bind_law_cons)

variable {Γ Δ L : Ctx} {V stat obs : Ty}

inductive Cells.Through (F : CellFamily stat V obs) :
    {L : Ctx} → Cells Δ L → (index : Var L V) → Val (L ++ Δ) obs →
      Val (L ++ Δ) (.real .nonneg) → Cells Δ L → Prop
  | head {L : Ctx} {param : Ty} {place : Val Δ param} {statistic : Val (param :: L) stat}
      {rest : Cells Δ L} {observation : Val ((V :: L) ++ Δ) obs} {behind : Val (L ++ Δ) obs}
      (observes : PartialRenaming.renameOption observation dropHead = some behind)
      (behindSafe : Safe behind Measure.Set.univ) :
      Through F (.cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest) .head observation
        (weightReading F place statistic (residualOf Δ) (behind.subst (splitImages L)))
        (.cons (movedCell F place statistic (residualOf Δ) (behind.subst (splitImages L))) rest)
  | tail {W : Ty} {L : Ctx} {cell : Cell Δ L W} {rest rest' : Cells Δ L} {index : Var L V}
      {observation : Val ((W :: L) ++ Δ) obs} {behind : Val (L ++ Δ) obs}
      {weight : Val (L ++ Δ) (.real .nonneg)}
      (observes : PartialRenaming.renameOption observation dropHead = some behind)
      (behindSafe : Safe behind Measure.Set.univ)
      (inner : Through F rest index behind weight rest') :
      Through F (.cons cell rest) (.tail index) observation (weight.weaken W) (.cons cell rest')

variable {F : CellFamily stat V obs} {cells cells' : Cells Δ L} {index : Var L V}
  {observation : Val (L ++ Δ) obs} {weight : Val (L ++ Δ) (.real .nonneg)}

theorem Cells.Through.weightSafe (through : Cells.Through F cells index observation weight cells') :
    cells.Defined → Safe weight Measure.Set.univ := by
  induction through with
  | @head L param place statistic rest observation behind observes behindSafe =>
      exact fun safe => Safe.subst _ _
        (weightImages_safe safe.1 safe.2.1 (residualOf_safe Δ)
          (Safe.subst _ _ (splitImages_safe L) behindSafe)) F.weightSafe
  | tail _ _ _ inner => exact fun safe => Safe.rename _ _ (inner safe.2.2)

theorem Cells.Through.defined (through : Cells.Through F cells index observation weight cells') :
    cells.Defined → cells'.Defined := by
  induction through with
  | @head L param place statistic rest observation behind observes behindSafe =>
      exact fun safe => ⟨Safe.pair safe.1 (residualOf_safe Δ),
        movedStatistic_safe F safe.2.1 (Safe.subst _ _ (splitImages_safe L) behindSafe), safe.2.2⟩
  | tail _ _ _ inner => exact fun safe => ⟨safe.1, safe.2.1, inner safe.2.2⟩

theorem Cells.Through.law {X : Space.{0, 0} SFinite.realSource} (absorbs : F.Absorbs)
    (residual : (environment Δ).Carrier)
    (through : Cells.Through F cells index observation weight cells') :
    ∀ (observationSafe : Safe observation Measure.Set.univ)
      (weightSafe : Safe weight Measure.Set.univ) (safe : cells.Defined) (safe' : cells'.Defined)
      (keep source target : Hom (environment L) (SFinite.object X)),
      (∀ latent, source latent = SFinite.scale X
        (F.likelihoodAt
          (Safe.Meaning.meaning observation observationSafe (joinOf (Γ₀ := Δ) L (latent, residual)))
          (Space.Types.lookup index latent), keep latent)) →
      (∀ latent, target latent = SFinite.scale X
        (finiteWeight
          (Safe.Meaning.meaning weight weightSafe (joinOf (Γ₀ := Δ) L (latent, residual))),
          keep latent)) →
      SFinite.bind (cells.law safe residual) source =
        SFinite.bind (cells'.law safe' residual) target := by
  induction through with
  | @head L param place statistic rest observation behind observes behindSafe =>
      intro observationSafe weightSafe safe safe' keep source target sourceAt targetAt
      have observedSafe : Safe (behind.subst (splitImages (Δ := Δ) L)) Measure.Set.univ :=
        Safe.subst _ _ (splitImages_safe L) behindSafe
      rw [bind_law_cons _ rest safe residual source, bind_law_cons _ rest safe' residual target]
      refine SFinite.bind_congr rfl fun latent => ?_
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
      have observedAt := Safe.Meaning.subst_at behind behindSafe (splitImages L) (splitImages_safe L)
        observedSafe _ (joinOf (Γ₀ := Δ) L (latent, residual)) (meaning_splitImages residual L latent)
      have conjugate := absorbs
        (Safe.Meaning.meaning statistic safe.2.1 (Safe.Meaning.meaning place safe.1 residual, latent))
        (Safe.Meaning.meaning (behind.subst (splitImages L)) observedSafe
          (Safe.Meaning.meaning (residualOf Δ) (residualOf_safe Δ) residual, latent))
      let keepAt : Hom (space V) (SFinite.object X) :=
        Hom.comp keep (Space.pair (Hom.identity _) (Hom.constant _ _ latent))
      refine ((SFinite.bind_congr
          (family_kernel F place statistic safe.1 safe.2.1 residual latent) fun value => ?_).trans
        ((SFinite.bind_weight (F.likelihoodAt _) (F.drawLaw _) keepAt).symm.trans
          ((congrArg (fun law => SFinite.bind law keepAt) conjugate).trans
            ((SFinite.scale_bind _ _ keepAt).symm.trans
              (bind_scale_constant _ _ keepAt).symm)))).trans
        (SFinite.bind_congr
          (moved_kernel F place statistic (residualOf Δ) (behind.subst (splitImages L)) safe.1
            safe.2.1 (residualOf_safe Δ) observedSafe safe'.1 safe'.2.1 residual latent).symm
          fun value => ?_)
      · show source (value, latent) = SFinite.scale _ (F.likelihoodAt _ value, keepAt value)
        rw [sourceAt (value, latent),
          Safe.PartialRenaming.meaning_at observation behind dropHead observes observationSafe
            behindSafe _ (joinOf (Γ₀ := Δ) L (latent, residual)) (fun
              | .head, _, found => by cases found
              | .tail _, _, found => by cases found; rfl),
          ← observedAt]
        rfl
      · symm
        show target (value, latent) = SFinite.scale _ (F.weightAt _ _, keepAt value)
        rw [targetAt (value, latent)]
        exact congrArg (fun factor => SFinite.scale _ (finiteWeight factor, keep (value, latent)))
          (weightReading_apply F place statistic (residualOf Δ) (behind.subst (splitImages L)) safe.1
            safe.2.1 (residualOf_safe Δ) observedSafe weightSafe value latent residual)
  | @tail W L cell rest rest' index observation behind weight observes behindSafe through inner =>
      intro observationSafe weightSafe safe safe' keep source target sourceAt targetAt
      have innerSafe : Safe weight Measure.Set.univ := through.weightSafe safe.2.2
      rw [bind_law_cons cell rest safe residual source, bind_law_cons cell rest' safe' residual target]
      refine inner behindSafe innerSafe safe.2.2 safe'.2.2
        (SFinite.bindContext
          (Hom.comp (cell.kernel safe.1 safe.2.1)
            (Space.pair (Hom.constant _ _ residual) (Hom.identity _)))
          (Hom.comp keep (Space.swap _ _))) _ _ (fun latent => ?_) (fun latent => ?_)
      · rw [SFinite.bindContext_apply, SFinite.bindContext_apply, ← bind_scale_constant]
        refine SFinite.bind_congr rfl fun value => ?_
        show source (value, latent) = _
        rw [sourceAt (value, latent),
          Safe.PartialRenaming.meaning_at observation behind dropHead observes observationSafe
            behindSafe _ (joinOf (Γ₀ := Δ) L (latent, residual)) (fun
              | .head, _, found => by cases found
              | .tail _, _, found => by cases found; rfl)]
        rfl
      · rw [SFinite.bindContext_apply, SFinite.bindContext_apply, ← bind_scale_constant]
        refine SFinite.bind_congr rfl fun value => ?_
        show target (value, latent) = _
        rw [targetAt (value, latent)]
        exact congrArg (fun factor => SFinite.scale _ (finiteWeight factor, keep (value, latent)))
          (Safe.Meaning.weaken weight innerSafe weightSafe value (joinOf (Γ₀ := Δ) L (latent, residual)))

theorem Cells.Through.restates {b : Frame Δ Γ} {F : CellFamily stat V obs}
    {index : Var b.latents V} {observation : Val (b.latents ++ Δ) obs}
    {read : Val (b.latents ++ Δ) (.real .nonneg)} {cells' : Cells Δ b.latents}
    {reading : Val (b.latents ++ Δ) V} {weight : Val Γ (.real .nonneg)}
    (scores : ScoresAt b weight reading F.likelihood observation)
    (readsAt : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (through : Cells.Through F b.cells index observation read cells')
    (absorbs : F.Absorbs) :
    Frame.Restates .refl (.cons .refl) b (Phrase.score weight)
      ⟨b.latents, cells', .cons read b.reads⟩ (Phrase.score (.var .head)) := fun safe => by
  have readSafe : Safe read Measure.Set.univ := through.weightSafe safe.cells
  have defined : Frame.Defined ⟨b.latents, cells', .cons read b.reads⟩ :=
    ⟨through.defined safe.cells, readSafe, safe.reads⟩
  refine ⟨defined, fun statementSafe => ⟨Safe.score scores.weightSafe, fun point => ?_⟩⟩
  rw [Drawn.bind_entry, Drawn.bind_entry]
  refine through.law absorbs point (scores.observationSafe safe) readSafe safe.cells defined.cells
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.constant _ (space .unit) ()) ((b.drawn safe).readAt point)))
    _ _ (fun latent => ?_) (fun latent => ?_)
  · show kept (Phrase.score weight) _ _ ((b.drawn safe).read (latent, point)) = _
    rw [kept_score_at weight _ scores.weightSafe, scores.scores safe point latent,
      reading_lookup readsAt (scores.readingSafe safe) latent point]
    rfl
  · show kept (Phrase.score (.var .head)) _ _
      ((Frame.drawn ⟨b.latents, cells', .cons read b.reads⟩ defined).read (latent, point)) = _
    rw [kept_score_at _ _ (Safe.var _)]
    exact congrArg
      (fun factor => SFinite.scale _ (finiteWeight factor,
        SFinite.pure (environment (.unit :: Γ)) ((), (b.drawn safe).read (latent, point))))
      (Safe.Values.var_apply _ _ _)

end RePPL.Inference.Marginal.Frame.Through
