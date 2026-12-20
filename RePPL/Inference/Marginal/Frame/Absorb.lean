module

public import RePPL.Api
public import RePPL.Inference.Marginal.Frame
public import RePPL.Ch.Meaning.Safe.PartialRenaming

@[expose] public section

namespace RePPL.Inference.Marginal.Frame.Absorb

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Δ L : Ctx} {A V obs : Ty} {g h : Grade}

inductive Cells.Rebase {stat : Ty} (F : DrawFamily stat V) (place : Val Δ stat) :
    {L : Ctx} → Cells Δ L → Var L V → Cells (stat :: Δ) L → Prop
  | head {L : Ctx} {rest : Cells Δ L} :
      Rebase F place (.cons (Cell.root F place) rest) .head
        (.cons (Cell.root F (.var .head)) (rest.weaken stat))
  | tail {W : Ty} {L : Ctx} {cell : Cell Δ L W} {rest : Cells Δ L} {index : Var L V}
      {rest' : Cells (stat :: Δ) L} :
      Rebase F place rest index rest' →
        Rebase F place (.cons cell rest) (.tail index) (.cons (cell.weaken stat) rest')

variable {stat : Ty} {F : DrawFamily stat V} {place : Val Δ stat}

theorem Cells.Rebase.placeSafe {cells : Cells Δ L} {index : Var L V} {cells' : Cells (stat :: Δ) L}
    (rebase : Cells.Rebase F place cells index cells') :
    cells.Defined → Safe place Measure.Set.univ := by
  induction rebase with
  | head => exact fun safe => safe.1
  | tail _ inner => exact fun safe => inner safe.2.2

theorem Cells.Rebase.defined {cells : Cells Δ L} {index : Var L V} {cells' : Cells (stat :: Δ) L}
    (rebase : Cells.Rebase F place cells index cells') : cells.Defined → cells'.Defined := by
  induction rebase with
  | @head L rest => exact fun safe => ⟨Safe.var _, safe.2.1, rest.safe_weaken _ safe.2.2⟩
  | @tail W L cell rest index rest' _ inner =>
      exact fun safe => ⟨Safe.rename cell.place (Renaming.weaken _) safe.1, safe.2.1, inner safe.2.2⟩

theorem bind_scale_constant {X Y : Space.{0, 0} SFinite.realSource} (law : SFinite.Law X)
    (factor : Probability.Real.ENNReal) (kernel : Hom X (SFinite.object Y)) :
    SFinite.bind law (Hom.comp (SFinite.scale Y)
        (Space.pair (Hom.constant X SFinite.weightSpace factor) kernel)) =
      SFinite.scale Y (factor, SFinite.bind law kernel) := by
  rw [← SFinite.bind_weight, SFinite.weight_const, ← SFinite.scale_bind]

theorem kernel_weaken (B : Ty) (cell : Cell Δ L V) (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (weakened : Safe (cell.weaken B).place Measure.Set.univ) (value : (space B).Carrier)
    (residual : (environment Δ).Carrier) (latent : (environment L).Carrier) :
    (cell.weaken B).kernel weakened statisticSafe ((value, residual), latent) =
      cell.kernel placeSafe statisticSafe (residual, latent) :=
  congrArg
    (fun place => Marginal.law cell.family.draw cell.family.drawSafe
      (Safe.Meaning.meaning cell.statistic statisticSafe (place, latent), ()))
    (Safe.Meaning.weaken cell.place placeSafe weakened value residual)

theorem Cells.Rebase.law (likelihood : Hom (space V) (space (.real .nonneg)))
    (evidence : Probability.Real.ENNReal) (residual : (environment Δ).Carrier)
    (moved : (space stat).Carrier) (placeSafe : Safe place Measure.Set.univ)
    (conjugate : SFinite.bind (F.drawLaw (Safe.Meaning.meaning place placeSafe residual))
        (weighted likelihood) = SFinite.scale _ (evidence, F.drawLaw moved))
    {cells : Cells Δ L} {index : Var L V} {cells' : Cells (stat :: Δ) L}
    (rebase : Cells.Rebase F place cells index cells') :
    ∀ (safe : cells.Defined) (safe' : cells'.Defined),
      SFinite.bind (cells.law safe residual)
          (weighted (Hom.comp likelihood (Space.Types.lookup index))) =
        SFinite.scale _ (evidence, cells'.law safe' (moved, residual)) := by
  induction rebase with
  | @head L rest =>
      intro safe safe'
      show SFinite.bind (SFinite.bindContext _ _ residual) _ =
        SFinite.scale _ (_, SFinite.bindContext _ _ _)
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc,
        Cells.law_weaken _ rest safe.2.2 safe'.2.2 moved residual, ← bind_scale_constant]
      refine SFinite.bind_congr rfl fun latent => ?_
      show SFinite.bind (SFinite.bindContext (Cell.kernel _ safe.1 safe.2.1) _ (residual, latent)) _ =
        SFinite.scale _ (evidence,
          SFinite.bindContext (Cell.kernel _ safe'.1 safe'.2.1) _ ((moved, residual), latent))
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc,
        Cell.kernel_root F place safe.1 safe.2.1 residual latent,
        Cell.kernel_root F (.var .head) safe'.1 safe'.2.1 (moved, residual) latent,
        show Safe.Meaning.meaning (.var .head) safe'.1 (moved, residual) = moved from
          Safe.Values.var_apply _ _ _,
        SFinite.scale_bind, ← conjugate, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun value => ?_
      show SFinite.bind (SFinite.pure _ (value, latent))
          (weighted (Hom.comp likelihood (Space.Types.lookup Var.head))) =
        SFinite.bind (weighted likelihood value) _
      rw [SFinite.pure_bind, bind_weighted]
      rfl
  | @tail W L cell rest index rest' _ inner =>
      intro safe safe'
      show SFinite.bind (SFinite.bindContext _ _ residual) _ =
        SFinite.scale _ (_, SFinite.bindContext _ _ _)
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc]
      refine ((SFinite.bind_congr rfl fun latent => ?_).trans
        (absorb_under (inner safe.2.2 safe'.2.2)
          (Space.curry (SFinite.bindContext (cell.kernel safe.1 safe.2.1)
            (Hom.comp (SFinite.unit _)
              (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))
            residual))).trans ?_
      · show SFinite.bind (SFinite.bindContext (cell.kernel safe.1 safe.2.1) _ (residual, latent)) _ =
          SFinite.scale _ (finiteWeight (likelihood (Space.Types.lookup index latent)),
            SFinite.bindContext (cell.kernel safe.1 safe.2.1) _ (residual, latent))
        rw [SFinite.bindContext_apply, SFinite.bind_assoc, ← bind_scale_constant]
        refine SFinite.bind_congr rfl fun value => ?_
        show SFinite.bind (SFinite.pure (environment (W :: L)) (value, latent)) (weighted _) = _
        rw [SFinite.pure_bind]
        rfl
      · refine congrArg (fun law => SFinite.scale _ (evidence, law))
          (SFinite.bind_congr rfl fun latent => ?_)
        show SFinite.bindContext (cell.kernel safe.1 safe.2.1) _ (residual, latent) =
          SFinite.bindContext ((cell.weaken stat).kernel safe'.1 safe'.2.1) _ ((moved, residual), latent)
        rw [SFinite.bindContext_apply, SFinite.bindContext_apply,
          kernel_weaken stat cell safe.1 safe.2.1 safe'.1 moved residual latent]
        rfl

structure _root_.RePPL.Inference.Marginal.Frame.Frame.Absorbs {stat : Ty} (b : Frame Δ Γ)
    (weight : Val Γ (.real .nonneg)) (weight' : Val Δ (.real .nonneg)) (move : Val Δ stat)
    (b' : Frame (stat :: Δ) (.unit :: Γ)) : Prop where
  weightSafe : Safe weight Measure.Set.univ
  residualSafe : b.Defined → Safe weight' Measure.Set.univ
  moveSafe : b.Defined → Safe move Measure.Set.univ
  defined : b.Defined → b'.Defined
  entry : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier),
    SFinite.bind ((b.drawn safe).entry residual)
        (kept (Phrase.score weight) (Safe.score weightSafe) (Hom.identity _)) =
      SFinite.scale _ (finiteWeight (Safe.Meaning.meaning weight' (residualSafe safe) residual),
        (b'.drawn (defined safe)).entry (Safe.Meaning.meaning move (moveSafe safe) residual, residual))

/-- Conjugate observation-absorption rule for marginalization judgments `J`:
integrates a source likelihood `Phrase.score weight` against a deferred latent
cell in frame `b`, replacing it in the residual program with the marginal
predictive weight `Phrase.score weight'` and returning the updated sufficient
statistic `move` into exit frame `b'`.

Requires `absorbs : b.Absorbs weight weight' move b'` certifying safety of
`weight`, `weight'`, and `move`, preservation of frame definedness, and exact
equality between scoring the entry frame and scaling the updated exit frame.

Applied automatically by `marginalize` whenever a score matches a registered
`@[frame_fact]` conjugate likelihood theorem. -/
@[api marginalization]
theorem J.absorb {stat : Ty} {b : Frame Δ Γ} {weight : Val Γ (.real .nonneg)}
    {weight' : Val Δ (.real .nonneg)} {move : Val Δ stat} {b' : Frame (stat :: Δ) (.unit :: Γ)}
    (absorbs : b.Absorbs weight weight' move b') :
    J .refl .refl b (Phrase.score weight)
      (Phrase.bind (Phrase.score weight') (Phrase.ret (move.weaken .unit))) b' :=
  ⟨fun safe => ⟨absorbs.defined safe,
    (Marg.of_score weight absorbs.weightSafe weight' (absorbs.residualSafe safe) move
      (absorbs.moveSafe safe) (fun residual _ => (absorbs.entry safe residual).symm)
      fun _ _ _ => trivial).exit_congr fun _ _ => rfl⟩⟩

theorem J.absorbFused {stat : Ty} {b : Frame Δ Γ} {weight : Val Γ (.real .nonneg)}
    {weight' : Val Δ (.real .nonneg)} {move : Val Δ stat}
    {update : Val Δ (.product (.real .nonneg) stat)}
    {b' : Frame (stat :: Δ) (.unit :: Γ)}
    (absorbs : b.Absorbs weight weight' move b')
    (updateSafe : b.Defined → Safe update Measure.Set.univ)
    (weightEq : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier),
      (Safe.Meaning.meaning update (updateSafe safe) residual).1 =
        Safe.Meaning.meaning weight' (absorbs.residualSafe safe) residual)
    (moveEq : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier),
      (Safe.Meaning.meaning update (updateSafe safe) residual).2 =
        Safe.Meaning.meaning move (absorbs.moveSafe safe) residual) :
    J .refl .refl b (Phrase.score weight)
      (Phrase.bind (Phrase.ret update)
        (Phrase.bind (Phrase.score (.projectFirst (.var .head)))
          (Phrase.ret (.projectSecond (.var (.tail .head)))))) b' := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨afterSafe, marg⟩ := (J.absorb absorbs).holds safe
  let body : Code (.product (.real .nonneg) stat :: Δ) .sfin stat :=
    Phrase.bind (Phrase.score (.projectFirst (.var .head)))
      (Phrase.ret (.projectSecond (.var (.tail .head))))
  have scoreSafe : Safe (Phrase.score (.projectFirst (.var (.head : Var (.product (.real .nonneg) stat :: Δ) _))))
      Measure.Set.univ :=
    Safe.score (Safe.projectFirst (Safe.var _))
  have retSafe : Safe (Phrase.ret (.projectSecond (.var (.tail .head : Var (.unit :: .product (.real .nonneg) stat :: Δ) _))))
      Measure.Set.univ :=
    Safe.ret (Safe.projectSecond (Safe.var _))
  have bodySafe : Safe body Measure.Set.univ := Safe.bind scoreSafe retSafe
  have fusedSafe : Safe (Phrase.bind (Phrase.ret update) body) Measure.Set.univ :=
    Safe.bind (Safe.ret (updateSafe safe)) bodySafe
  refine ⟨afterSafe, marg.residual_congr fusedSafe fun safe' origSafe residual => ?_⟩
  have lhs : law (Phrase.bind (Phrase.ret update) body) safe' residual =
      SFinite.scale _ (finiteWeight (Safe.Meaning.meaning update (updateSafe safe) residual).1,
        SFinite.pure _ (Safe.Meaning.meaning update (updateSafe safe) residual).2) := by
    rw [law_bind (Phrase.ret update) body safe' (Safe.ret (updateSafe safe)) bodySafe residual,
      law_ret update (Safe.ret (updateSafe safe)) (updateSafe safe) residual, SFinite.pure_bind]
    change law body bodySafe (Safe.Meaning.meaning update (updateSafe safe) residual, residual) = _
    rw [law_bind _ _ bodySafe scoreSafe retSafe,
      law_score _ scoreSafe (Safe.projectFirst (Safe.var _)),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply,
      ← SFinite.scale_bind, SFinite.pure_bind]
    change SFinite.scale _ (_, law _ retSafe ((), Safe.Meaning.meaning update (updateSafe safe) residual, residual)) = _
    rw [law_ret _ retSafe (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
    rfl
  have rhs : law (Phrase.bind (Phrase.score weight') (Phrase.ret (move.weaken .unit))) origSafe residual =
      SFinite.scale _ (finiteWeight (Safe.Meaning.meaning weight' (absorbs.residualSafe safe) residual),
        SFinite.pure _ (Safe.Meaning.meaning move (absorbs.moveSafe safe) residual)) := by
    have weakSafe : Safe (move.weaken .unit) Measure.Set.univ :=
      Safe.rename _ _ (absorbs.moveSafe safe)
    rw [law_bind (Phrase.score weight') (Phrase.ret (move.weaken .unit)) origSafe
        (Safe.score (absorbs.residualSafe safe)) (Safe.ret weakSafe) residual,
      law_score weight' _ (absorbs.residualSafe safe), ← SFinite.scale_bind, SFinite.pure_bind]
    change SFinite.scale _ (_, law (Phrase.ret (move.weaken .unit)) (Safe.ret weakSafe) ((), residual)) = _
    rw [law_ret (move.weaken .unit) (Safe.ret weakSafe) weakSafe ((), residual),
      Safe.Meaning.weaken move (absorbs.moveSafe safe) weakSafe () residual]
    rfl
  change law (Phrase.bind (Phrase.ret update) body) safe' residual =
    law (Phrase.bind (Phrase.score weight') (Phrase.ret (move.weaken .unit))) origSafe residual
  rw [lhs, rhs, weightEq safe residual, moveEq safe residual]

theorem Cells.Rebase.absorbs {stat obs : Ty} {b : Frame Δ Γ} {index : Var b.latents V}
    {weight : Val Γ (.real .nonneg)} {observation : Val Δ obs} {place : Val Δ stat}
    {cells' : Cells (stat :: Δ) b.latents} {family : CellFamily stat V obs}
    {reading : Val (b.latents ++ Δ) V} {observed : Val (b.latents ++ Δ) obs}
    (rebase : Cells.Rebase family.toDrawFamily place b.cells index cells')
    (scores : ScoresAt b weight reading family.likelihood observed)
    (reads : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (observes : PartialRenaming.renameOption observed (dropFront b.latents) = some observation)
    (observationSafe : Safe observation Measure.Set.univ)
    (absorbs : family.Absorbs) :
    b.Absorbs weight (family.weight.subst (two place observation))
      (family.move.subst (two place observation))
      ⟨b.latents, cells', .cons .unit (b.reads.weaken stat)⟩ := by
  have images : b.Defined → ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (two place observation boundVar) Measure.Set.univ := fun safe => fun
    | .head => rebase.placeSafe safe.cells
    | .tail .head => observationSafe
  refine ⟨scores.weightSafe, fun safe => Safe.subst _ _ (images safe) family.weightSafe,
    fun safe => Safe.subst _ _ (images safe) family.moveSafe,
    fun safe => ⟨rebase.defined safe.cells, Safe.unit, Reads.safe_rename _ _ b.reads safe.reads⟩,
    fun safe residual => ?_⟩
  have placeSafe := rebase.placeSafe safe.cells
  have weightSafe := Safe.subst _ _ (images safe) family.weightSafe
  have moveSafe := Safe.subst _ _ (images safe) family.moveSafe
  have after : Frame.Defined ⟨b.latents, cells', .cons .unit (b.reads.weaken stat)⟩ :=
    ⟨rebase.defined safe.cells, Safe.unit, Reads.safe_rename _ _ b.reads safe.reads⟩
  refine ((b.drawn safe).score_entry weight scores.weightSafe (cells'.law after.cells)
    (finiteWeight (Safe.Meaning.meaning (family.weight.subst (two place observation)) weightSafe residual))
    (Safe.Meaning.meaning (family.move.subst (two place observation)) moveSafe residual) residual ?_).trans
    (congrArg (fun law => SFinite.scale _ (_, law))
      (entry_congr _ rfl fun latent =>
        Prod.ext rfl (Reads.env_weaken stat b.reads safe.reads after.reads.2 latent _ residual).symm))
  have weightAt := Safe.Meaning.subst_at family.weight family.weightSafe (two place observation)
    (images safe) weightSafe residual
    (Safe.Meaning.meaning place placeSafe residual,
      (Safe.Meaning.meaning observation observationSafe residual, ()))
    (fun | .head => rfl | .tail .head => rfl)
  have moveAt := Safe.Meaning.subst_at family.move family.moveSafe (two place observation)
    (images safe) moveSafe residual
    (Safe.Meaning.meaning place placeSafe residual,
      (Safe.Meaning.meaning observation observationSafe residual, ()))
    (fun | .head => rfl | .tail .head => rfl)
  rw [weightAt, moveAt]
  have readsAt : Hom.comp (Safe.Meaning.meaning weight scores.weightSafe)
        ((b.drawn safe).readAt residual) =
      Hom.comp
        (Hom.comp (Safe.Meaning.meaning family.likelihood scores.likelihoodSafe)
          (Space.pair (Hom.identity _)
            (Hom.constant _ (environment [obs])
              (Safe.Meaning.meaning observation observationSafe residual, ()))))
        (Space.Types.lookup index) :=
    Hom.ext fun latent => (scores.scores safe residual latent).trans (by
      rw [reading_lookup reads (scores.readingSafe safe) latent residual,
        Safe.PartialRenaming.meaning_at observed observation (dropFront b.latents) observes
          (scores.observationSafe safe) observationSafe (joinOf (Γ₀ := Δ) b.latents (latent, residual)) residual
          fun boundVar image found => by
            rw [← inBack_of_dropFront b.latents boundVar image found, lookup_inBack, backOf_joinOf]]
      rfl)
  rw [readsAt]
  exact rebase.law _ _ residual _ placeSafe
    ((SFinite.bind_congr rfl fun _ => rfl).trans
      (absorbs _ (Safe.Meaning.meaning observation observationSafe residual)))
    safe.cells after.cells

theorem Cells.Rebase.absorbsFused {stat obs : Ty} {b : Frame Δ Γ} {index : Var b.latents V}
    {weight : Val Γ (.real .nonneg)} {observation : Val Δ obs} {place : Val Δ stat}
    {cells' : Cells (stat :: Δ) b.latents} {family : CellFamily stat V obs}
    {update : Val [stat, obs] (.product (.real .nonneg) stat)}
    {reading : Val (b.latents ++ Δ) V} {observed : Val (b.latents ++ Δ) obs}
    (rebase : Cells.Rebase family.toDrawFamily place b.cells index cells')
    (scores : ScoresAt b weight reading family.likelihood observed)
    (reads : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (observes : PartialRenaming.renameOption observed (dropFront b.latents) = some observation)
    (observationSafe : Safe observation Measure.Set.univ)
    (absorbs : family.Absorbs)
    (updateSafe : Safe update Measure.Set.univ)
    (weightEq : ∀ statistic seen,
      (Safe.Meaning.meaning update updateSafe (statistic, seen, ())).1 =
        Safe.Meaning.meaning family.weight family.weightSafe (statistic, seen, ()))
    (moveEq : ∀ statistic seen,
      (Safe.Meaning.meaning update updateSafe (statistic, seen, ())).2 =
        Safe.Meaning.meaning family.move family.moveSafe (statistic, seen, ())) :
    J .refl .refl b (Phrase.score weight)
      (Phrase.bind (Phrase.ret (update.subst (two place observation)))
        (Phrase.bind (Phrase.score (.projectFirst (.var .head)))
          (Phrase.ret (.projectSecond (.var (.tail .head))))))
      ⟨b.latents, cells', .cons .unit (b.reads.weaken stat)⟩ := by
  have images : b.Defined → ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (two place observation boundVar) Measure.Set.univ := fun safe => fun
    | .head => rebase.placeSafe safe.cells
    | .tail .head => observationSafe
  refine J.absorbFused (rebase.absorbs scores reads observes observationSafe absorbs)
    (fun safe => Safe.subst _ _ (images safe) updateSafe) (fun safe residual => ?_) (fun safe residual => ?_)
  · have hU := Safe.Meaning.subst_at update updateSafe (two place observation) (images safe)
      (Safe.subst _ _ (images safe) updateSafe) residual
      (Safe.Meaning.meaning place (rebase.placeSafe safe.cells) residual,
        (Safe.Meaning.meaning observation observationSafe residual, ()))
      (fun | .head => rfl | .tail .head => rfl)
    have hW := Safe.Meaning.subst_at family.weight family.weightSafe (two place observation) (images safe)
      (Safe.subst _ _ (images safe) family.weightSafe) residual
      (Safe.Meaning.meaning place (rebase.placeSafe safe.cells) residual,
        (Safe.Meaning.meaning observation observationSafe residual, ()))
      (fun | .head => rfl | .tail .head => rfl)
    exact (congrArg Prod.fst hU).trans ((weightEq _ _).trans hW.symm)
  · have hU := Safe.Meaning.subst_at update updateSafe (two place observation) (images safe)
      (Safe.subst _ _ (images safe) updateSafe) residual
      (Safe.Meaning.meaning place (rebase.placeSafe safe.cells) residual,
        (Safe.Meaning.meaning observation observationSafe residual, ()))
      (fun | .head => rfl | .tail .head => rfl)
    have hM := Safe.Meaning.subst_at family.move family.moveSafe (two place observation) (images safe)
      (Safe.subst _ _ (images safe) family.moveSafe) residual
      (Safe.Meaning.meaning place (rebase.placeSafe safe.cells) residual,
        (Safe.Meaning.meaning observation observationSafe residual, ()))
      (fun | .head => rfl | .tail .head => rfl)
    exact (congrArg Prod.snd hU).trans ((moveEq _ _).trans hM.symm)

end RePPL.Inference.Marginal.Frame.Absorb
