module

public import RePPL.Inference.Marginal.Frame.Exchange
public import RePPL.Inference.Marginal.Frame.Absorb
public import RePPL.Inference.Marginal.Frame.Pack

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Through

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Absorb (bind_scale_constant)
open RePPL.Inference.Marginal.Frame.Pack

variable {Γ Δ L : Ctx} {B V Q R T param stat obs : Ty} {h : Grade}

def behind : Renaming L ((V :: L) ++ Δ) :=
  fun boundVar => inFront (Δ := Δ) (L := V :: L) (.tail boundVar)

def beneath (value : Val Δ T) : Substitution (T :: L) ((V :: L) ++ Δ) := fun
  | .head => value.rename (inBack (V :: L))
  | .tail boundVar => .var (behind (V := V) (Δ := Δ) boundVar)

theorem beneath_safe {value : Val Δ T} (valueSafe : Safe value Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (T :: L) ty),
      Safe (beneath (V := V) value boundVar) Measure.Set.univ := fun
  | .head => Safe.rename _ _ valueSafe
  | .tail _ => Safe.var _

theorem meaning_beneath {ty : Ty} (phrase : Val (T :: L) ty) (phraseSafe : Safe phrase Measure.Set.univ)
    (value : Val Δ T) (valueSafe : Safe value Measure.Set.univ)
    (substituted : Safe (phrase.subst (beneath (V := V) value)) Measure.Set.univ)
    (head : (space V).Carrier) (latent : (environment L).Carrier) (point : (environment Δ).Carrier) :
    Safe.Meaning.meaning (phrase.subst (beneath (V := V) value)) substituted
        (joinOf (Γ₀ := Δ) (V :: L) ((head, latent), point)) =
      Safe.Meaning.meaning phrase phraseSafe (Safe.Meaning.meaning value valueSafe point, latent) :=
  Safe.Meaning.subst_at phrase phraseSafe _ (beneath_safe valueSafe) substituted _ _ fun
    | .head => meaning_inBack (L := V :: L) value valueSafe _ (head, latent) point
    | .tail boundVar =>
        (Safe.Values.var_apply _ _ _).trans
          ((lookup_inFront (Γ₀ := Δ) (Γ₁ := V :: L) (.tail boundVar) _).trans
            (congrArg (Space.Types.lookup (Var.tail (other := V) boundVar))
              (frontOf_joinOf (V :: L) (head, latent) point)))

theorem family_kernel (F : CellFamily stat V obs) (place : Val Δ param)
    (statistic : Val (param :: L) stat) (placeSafe : Safe place Measure.Set.univ)
    (statisticSafe : Safe statistic Measure.Set.univ)
    (point : (environment Δ).Carrier) (latent : (environment L).Carrier) :
    (⟨stat, F.toDrawFamily, param, place, statistic⟩ : Cell Δ L V).kernel placeSafe statisticSafe
        (point, latent) =
      F.drawLaw (Safe.Meaning.meaning statistic statisticSafe
        (Safe.Meaning.meaning place placeSafe point, latent)) := rfl

def movedStatistic (F : CellFamily stat V obs) (statistic : Val (param :: L) stat)
    (observedMap : Val (R :: L) obs) : Val (.product param R :: L) stat :=
  F.move.subst (two (statistic.subst (under (.projectFirst (.var .head))))
    (observedMap.subst (under (.projectSecond (.var .head)))))

theorem movedStatistic_safe (F : CellFamily stat V obs) {statistic : Val (param :: L) stat}
    {observedMap : Val (R :: L) obs} (statisticSafe : Safe statistic Measure.Set.univ)
    (observedMapSafe : Safe observedMap Measure.Set.univ) :
    Safe (movedStatistic F statistic observedMap) Measure.Set.univ :=
  Safe.subst _ _ (fun
    | .head => Safe.subst _ _ (under_safe (Safe.projectFirst (Safe.var _))) statisticSafe
    | .tail .head => Safe.subst _ _ (under_safe (Safe.projectSecond (Safe.var _))) observedMapSafe)
    F.moveSafe

def movedCell (F : CellFamily stat V obs) (place : Val Δ param) (statistic : Val (param :: L) stat)
    (observed : Val Δ R) (observedMap : Val (R :: L) obs) : Cell Δ L V :=
  ⟨stat, F.toDrawFamily, .product param R, .pair place observed, movedStatistic F statistic observedMap⟩

theorem moved_kernel (F : CellFamily stat V obs) (place : Val Δ param)
    (statistic : Val (param :: L) stat) (observed : Val Δ R) (observedMap : Val (R :: L) obs)
    (placeSafe : Safe place Measure.Set.univ) (statisticSafe : Safe statistic Measure.Set.univ)
    (observedSafe : Safe observed Measure.Set.univ) (observedMapSafe : Safe observedMap Measure.Set.univ)
    (pairSafe : Safe (movedCell F place statistic observed observedMap).place Measure.Set.univ)
    (movedSafe : Safe (movedCell F place statistic observed observedMap).statistic Measure.Set.univ)
    (point : (environment Δ).Carrier) (latent : (environment L).Carrier) :
    (movedCell F place statistic observed observedMap).kernel pairSafe movedSafe (point, latent) =
      F.drawLaw (Safe.Meaning.meaning F.move F.moveSafe
        (Safe.Meaning.meaning statistic statisticSafe (Safe.Meaning.meaning place placeSafe point, latent),
          (Safe.Meaning.meaning observedMap observedMapSafe
            (Safe.Meaning.meaning observed observedSafe point, latent), ()))) := by
  have paired := Safe.Rules.pair_apply place observed pairSafe placeSafe observedSafe point
  have firstSafe : Safe (Phrase.projectFirst (.var .head) : Val (.product param R :: L) param)
      Measure.Set.univ := Safe.projectFirst (Safe.var _)
  have secondSafe : Safe (Phrase.projectSecond (.var .head) : Val (.product param R :: L) R)
      Measure.Set.univ := Safe.projectSecond (Safe.var _)
  have outerSafe : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (two (statistic.subst (under (.projectFirst (.var .head))))
        (observedMap.subst (under (.projectSecond (.var .head)))) boundVar :
          Val (.product param R :: L) ty) Measure.Set.univ := fun
    | .head => Safe.subst _ _ (under_safe firstSafe) statisticSafe
    | .tail .head => Safe.subst _ _ (under_safe secondSafe) observedMapSafe
  refine congrArg F.drawLaw (Safe.Meaning.subst_at F.move F.moveSafe _ outerSafe movedSafe
    (Safe.Meaning.meaning (Phrase.pair place observed) pairSafe point, latent) _ fun
    | .head =>
        (meaning_under statistic statisticSafe _ firstSafe _ _ latent).trans
          (congrArg (fun first => Safe.Meaning.meaning statistic statisticSafe (first, latent))
            ((Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
              ((congrArg Prod.fst (Safe.Values.var_apply _ _ _)).trans (congrArg Prod.fst paired))))
    | .tail .head =>
        (meaning_under observedMap observedMapSafe _ secondSafe _ _ latent).trans
          (congrArg (fun second => Safe.Meaning.meaning observedMap observedMapSafe (second, latent))
            ((Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
              ((congrArg Prod.snd (Safe.Values.var_apply _ _ _)).trans (congrArg Prod.snd paired)))))

def weightReading (F : CellFamily stat V obs) (place : Val Δ param) (statistic : Val (param :: L) stat)
    (observed : Val Δ R) (observedMap : Val (R :: L) obs) : Val ((V :: L) ++ Δ) (.real .nonneg) :=
  F.weight.subst (two (statistic.subst (beneath place)) (observedMap.subst (beneath observed)))

theorem weightImages_safe {place : Val Δ param} {statistic : Val (param :: L) stat}
    {observed : Val Δ R} {observedMap : Val (R :: L) obs}
    (placeSafe : Safe place Measure.Set.univ) (statisticSafe : Safe statistic Measure.Set.univ)
    (observedSafe : Safe observed Measure.Set.univ) (observedMapSafe : Safe observedMap Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (two (statistic.subst (beneath (V := V) place)) (observedMap.subst (beneath (V := V) observed))
        boundVar) Measure.Set.univ := fun
  | .head => Safe.subst _ _ (beneath_safe placeSafe) statisticSafe
  | .tail .head => Safe.subst _ _ (beneath_safe observedSafe) observedMapSafe

theorem weightReading_apply (F : CellFamily stat V obs) (place : Val Δ param)
    (statistic : Val (param :: L) stat) (observed : Val Δ R) (observedMap : Val (R :: L) obs)
    (placeSafe : Safe place Measure.Set.univ) (statisticSafe : Safe statistic Measure.Set.univ)
    (observedSafe : Safe observed Measure.Set.univ) (observedMapSafe : Safe observedMap Measure.Set.univ)
    (safe : Safe (weightReading F place statistic observed observedMap) Measure.Set.univ)
    (value : (space V).Carrier) (latent : (environment L).Carrier) (point : (environment Δ).Carrier) :
    Safe.Meaning.meaning (weightReading F place statistic observed observedMap) safe
        (joinOf (Γ₀ := Δ) (V :: L) ((value, latent), point)) =
      Safe.Meaning.meaning F.weight F.weightSafe
        (Safe.Meaning.meaning statistic statisticSafe (Safe.Meaning.meaning place placeSafe point, latent),
          (Safe.Meaning.meaning observedMap observedMapSafe
            (Safe.Meaning.meaning observed observedSafe point, latent), ())) :=
  Safe.Meaning.subst_at F.weight F.weightSafe _
    (weightImages_safe placeSafe statisticSafe observedSafe observedMapSafe) safe _ _ fun
    | .head => meaning_beneath statistic statisticSafe place placeSafe _ value latent point
    | .tail .head => meaning_beneath observedMap observedMapSafe observed observedSafe _ value latent point

theorem kept_score_at {K : Space.{0, 0} SFinite.realSource} (weight : Val Γ (.real .nonneg))
    (safe : Safe (Phrase.score weight) Measure.Set.univ) (weightSafe : Safe weight Measure.Set.univ)
    (keep : Hom (environment (.unit :: Γ)) K) (input : (environment Γ).Carrier) :
    kept (Phrase.score weight) safe keep input =
      SFinite.scale K (finiteWeight (Safe.Meaning.meaning weight weightSafe input),
        SFinite.pure K (keep ((), input))) := by
  rw [kept_apply, law_score weight safe weightSafe input, ← SFinite.scale_bind, SFinite.pure_bind]
  rfl

theorem restates {reads : Reads Δ (V :: L) Γ} {rest : Cells Δ L}
    {F : CellFamily stat V obs} {place : Val Δ param} {statistic : Val (param :: L) stat}
    {observed : Val Δ R} {observedMap : Val (R :: L) obs} {reading : Val ((V :: L) ++ Δ) V}
    {weight : Val Γ (.real .nonneg)}
    (scores : ScoresAt ⟨V :: L, .cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest, reads⟩
      weight reading F.likelihood (observedMap.subst (beneath observed)))
    (readsHead : PartialRenaming.renameOption reading (dropBack (V :: L)) = some (.var .head))
    (observedSafe : Safe observed Measure.Set.univ) (observedMapSafe : Safe observedMap Measure.Set.univ)
    (absorbs : F.Absorbs) :
    Frame.Restates .refl (.cons .refl)
      ⟨V :: L, .cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest, reads⟩ (Phrase.score weight)
      ⟨V :: L, .cons (movedCell F place statistic observed observedMap) rest,
        .cons (weightReading F place statistic observed observedMap) reads⟩
      (Phrase.score (.var .head)) := fun safe => by
  have placeSafe : Safe place Measure.Set.univ := safe.cells.1
  have statisticSafe : Safe statistic Measure.Set.univ := safe.cells.2.1
  have readingSafe : Safe (weightReading F place statistic observed observedMap) Measure.Set.univ :=
    Safe.subst _ _ (weightImages_safe placeSafe statisticSafe observedSafe observedMapSafe) F.weightSafe
  have through : Frame.Defined ⟨V :: L, .cons (movedCell F place statistic observed observedMap) rest,
      .cons (weightReading F place statistic observed observedMap) reads⟩ :=
    ⟨⟨Safe.pair placeSafe observedSafe, movedStatistic_safe F statisticSafe observedMapSafe,
      safe.cells.2.2⟩, readingSafe, safe.reads⟩
  refine ⟨through, fun statementSafe => ⟨Safe.score scores.weightSafe, fun point => ?_⟩⟩
  rw [Drawn.bind_entry, Drawn.bind_entry]
  show SFinite.bind (SFinite.bindContext _ _ point) _ = SFinite.bind (SFinite.bindContext _ _ point) _
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun latent => ?_
  show SFinite.bind
      (SFinite.bindContext (Cell.kernel _ safe.cells.1 safe.cells.2.1) _ (point, latent)) _ =
    SFinite.bind
      (SFinite.bindContext (Cell.kernel _ through.cells.1 through.cells.2.1) _ (point, latent)) _
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc, SFinite.bind_assoc,
    family_kernel F place statistic safe.cells.1 safe.cells.2.1 point latent,
    moved_kernel F place statistic observed observedMap placeSafe statisticSafe observedSafe
      observedMapSafe through.cells.1 through.cells.2.1 point latent]
  have conjugate := absorbs
    (Safe.Meaning.meaning statistic statisticSafe (Safe.Meaning.meaning place placeSafe point, latent))
    (Safe.Meaning.meaning observedMap observedMapSafe
      (Safe.Meaning.meaning observed observedSafe point, latent))
  let keepRead : Hom (space V) (SFinite.object (environment (.unit :: Γ))) :=
    Hom.comp (SFinite.unit _)
      (Space.pair (Hom.constant _ (space .unit) ())
        (Hom.comp
          ((Frame.drawn ⟨V :: L, .cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest, reads⟩
            safe).readAt point)
          (Space.pair (Hom.identity _) (Hom.constant _ _ latent))))
  refine ((SFinite.bind_congr rfl fun value => ?_).trans
    ((SFinite.bind_weight (F.likelihoodAt _) (F.drawLaw _) keepRead).symm.trans
      ((congrArg (fun law => SFinite.bind law keepRead) conjugate).trans
        ((SFinite.scale_bind _ _ keepRead).symm.trans
          (bind_scale_constant _ _ keepRead).symm)))).trans
    (SFinite.bind_congr rfl fun value => ?_)
  · show SFinite.bind (SFinite.pure (environment (V :: L)) (value, latent)) _ =
      SFinite.scale _ (F.likelihoodAt _ value, keepRead value)
    rw [SFinite.pure_bind]
    show kept (Phrase.score weight) _ _
        ((Frame.drawn ⟨V :: L, .cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest, reads⟩
          safe).read ((value, latent), point)) = _
    rw [kept_score_at weight _ scores.weightSafe, scores.scores safe point (value, latent),
      reading_lookup readsHead (scores.readingSafe safe) (value, latent) point,
      meaning_beneath observedMap observedMapSafe observed observedSafe (scores.observationSafe safe)
        value latent point]
    rfl
  · symm
    show SFinite.bind (SFinite.pure (environment (V :: L)) (value, latent)) _ =
      SFinite.scale _ (F.weightAt _ _, keepRead value)
    rw [SFinite.pure_bind]
    show kept (Phrase.score (.var .head)) _ _
        ((Frame.drawn ⟨V :: L, .cons (movedCell F place statistic observed observedMap) rest,
          .cons (weightReading F place statistic observed observedMap) reads⟩ through).read
          ((value, latent), point)) = _
    rw [kept_score_at _ _ (Safe.var _)]
    exact congrArg
      (fun factor => SFinite.scale _ (finiteWeight factor,
        SFinite.pure (environment (.unit :: Γ))
          ((), (Frame.drawn ⟨V :: L, .cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest, reads⟩
            safe).read ((value, latent), point))))
      ((Safe.Values.var_apply _ _ _).trans
        (weightReading_apply F place statistic observed observedMap placeSafe statisticSafe observedSafe
          observedMapSafe readingSafe value latent point))

theorem ScoresAt.behind {reads : Reads Δ (V :: L) Γ} {cells : Cells Δ (V :: L)}
    {likelihood : Val [T, obs] (.real .nonneg)}
    {observation : Val ((V :: L) ++ Δ) obs} {behind : Val (L ++ Δ) obs}
    {reading : Val ((V :: L) ++ Δ) T} {weight : Val Γ (.real .nonneg)}
    (scores : ScoresAt ⟨V :: L, cells, reads⟩ weight reading likelihood observation)
    (observes : PartialRenaming.renameOption observation dropHead = some behind)
    (behindSafe : Safe behind Measure.Set.univ) :
    ScoresAt ⟨V :: L, cells, reads⟩ weight reading likelihood
      ((behind.subst (splitImages L)).subst (beneath (residualOf Δ))) := by
  have mapSafe : Safe (behind.subst (splitImages L)) Measure.Set.univ :=
    Safe.subst _ _ (splitImages_safe L) behindSafe
  refine ⟨scores.weightSafe, scores.readingSafe, scores.likelihoodSafe,
    fun _ => Safe.subst _ _ (beneath_safe (residualOf_safe Δ)) mapSafe, fun safe point latent => ?_⟩
  obtain ⟨value, latent⟩ := latent
  rw [scores.scores safe point (value, latent)]
  refine congrArg (fun value => Safe.Meaning.meaning likelihood scores.likelihoodSafe (_, (value, ()))) ?_
  rw [meaning_beneath _ mapSafe _ (residualOf_safe Δ) _ value latent point,
    Safe.Meaning.subst_at behind behindSafe (splitImages L) (splitImages_safe L) mapSafe _
      (joinOf (Γ₀ := Δ) L (latent, point)) (meaning_splitImages point L latent)]
  exact Safe.PartialRenaming.meaning_at observation behind dropHead observes (scores.observationSafe safe)
    behindSafe _ _ fun
      | .head, _, found => by cases found
      | .tail _, _, found => by cases found; rfl

theorem restates_read {reads : Reads Δ (V :: L) Γ} {rest : Cells Δ L}
    {F : CellFamily stat V obs} {place : Val Δ param} {statistic : Val (param :: L) stat}
    {observation : Val ((V :: L) ++ Δ) obs} {behind : Val (L ++ Δ) obs}
    {reading : Val ((V :: L) ++ Δ) V} {weight : Val Γ (.real .nonneg)}
    (scores : ScoresAt ⟨V :: L, .cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest, reads⟩
      weight reading F.likelihood observation)
    (readsHead : PartialRenaming.renameOption reading (dropBack (V :: L)) = some (.var .head))
    (observes : PartialRenaming.renameOption observation dropHead = some behind)
    (behindSafe : Safe behind Measure.Set.univ)
    (absorbs : F.Absorbs) :
    Frame.Restates .refl (.cons .refl)
      ⟨V :: L, .cons ⟨stat, F.toDrawFamily, param, place, statistic⟩ rest, reads⟩ (Phrase.score weight)
      ⟨V :: L, .cons (movedCell F place statistic (residualOf Δ) (behind.subst (splitImages L))) rest,
        .cons (weightReading F place statistic (residualOf Δ) (behind.subst (splitImages L))) reads⟩
      (Phrase.score (.var .head)) :=
  restates (ScoresAt.behind scores observes behindSafe) readsHead (residualOf_safe Δ)
    (Safe.subst _ _ (splitImages_safe L) behindSafe) absorbs

end RePPL.Inference.Marginal.Frame.Through
