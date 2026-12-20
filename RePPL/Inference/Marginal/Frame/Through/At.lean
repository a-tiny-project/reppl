module

public import RePPL.Inference.Marginal.Frame.Through
public import RePPL.Inference.Marginal.Frame.Front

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
open RePPL.Inference.Marginal.Frame.ForceAt (without insertAt)
open RePPL.Inference.Marginal.Frame.Front (frontAt lookup_frontAt Cells.Fronted)

variable {Γ Δ L : Ctx} {B V Q R T param stat obs : Ty} {h : Grade}

theorem ScoresAt.front {L : Ctx} {cells : Cells Δ L} {index : Var L V}
    {cells' : Cells Δ (V :: without L index)} {reads : Reads Δ L Γ}
    {weight : Val Γ (.real .nonneg)} {reading : Val (L ++ Δ) T} {likelihood : Val [T, obs] (.real .nonneg)}
    {observation : Val (L ++ Δ) obs}
    (scores : ScoresAt ⟨L, cells, reads⟩ weight reading likelihood observation)
    (back : Frame.Defined ⟨V :: without L index, cells', reads.rename (frontAt L index) id⟩ →
      Frame.Defined ⟨L, cells, reads⟩) :
    ScoresAt ⟨V :: without L index, cells', reads.rename (frontAt L index) id⟩ weight
      (reading.rename (frontAt L index)) likelihood (observation.rename (frontAt L index)) where
  weightSafe := scores.weightSafe
  readingSafe safe' := Safe.rename _ _ (scores.readingSafe (back safe'))
  likelihoodSafe := scores.likelihoodSafe
  observationSafe safe' := Safe.rename _ _ (scores.observationSafe (back safe'))
  scores safe' residual latent := by
    have safe := back safe'
    refine (congrArg (Safe.Meaning.meaning weight scores.weightSafe)
      (Reads.env_rename (frontAt L index) id latent residual (insertAt L index latent) residual
        (lookup_frontAt residual L index latent)
        (fun _ => rfl) reads safe.reads safe'.reads)).trans ?_
    refine (scores.scores safe residual (insertAt L index latent)).trans ?_
    rw [Safe.Meaning.rename_at reading (scores.readingSafe safe) (frontAt L index)
        (Safe.rename _ _ (scores.readingSafe safe)) _ _ (lookup_frontAt residual L index latent),
      Safe.Meaning.rename_at observation (scores.observationSafe safe) (frontAt L index)
        (Safe.rename _ _ (scores.observationSafe safe)) _ _ (lookup_frontAt residual L index latent)]

theorem frontAt_inFront : (L : Ctx) → (index : Var L V) →
    frontAt (Δ := Δ) L index (inFront index) = (.head : Var ((V :: without L index) ++ Δ) V)
  | _ :: _, .head => rfl
  | _ :: L, .tail index => by
      show insertSecond _ (frontAt L index (inFront index)) = _
      rw [frontAt_inFront L index]
      rfl

theorem readsHead_front {L : Ctx} {index : Var L V} {reading : Val (L ++ Δ) V}
    (readsAt : PartialRenaming.renameOption reading (dropBack L) = some (.var index)) :
    PartialRenaming.renameOption (reading.rename (frontAt L index)) (dropBack (V :: without L index)) =
      some (.var .head) := by
  have renamed : (Phrase.var (inFront (Δ := Δ) index) : Val (L ++ Δ) V) = reading :=
    PartialRenaming.rename_of_renameOption _ (dropBack L) inFront (inFront_of_dropBack L) readsAt
  subst renamed
  show PartialRenaming.renameOption (Phrase.var (frontAt L index (inFront index))) _ = _
  rw [frontAt_inFront L index]
  rfl

theorem restates_at {L : Ctx} {cells : Cells Δ L} {index : Var L V} {rest : Cells Δ (without L index)}
    {reads : Reads Δ L Γ} {F : CellFamily stat V obs} {place : Val Δ param}
    {statistic : Val (param :: without L index) stat} {observation : Val (L ++ Δ) obs}
    {behind : Val (without L index ++ Δ) obs} {reading : Val (L ++ Δ) V}
    {weight : Val Γ (.real .nonneg)}
    (scores : ScoresAt ⟨L, cells, reads⟩ weight reading F.likelihood observation)
    (readsAt : PartialRenaming.renameOption reading (dropBack L) = some (.var index))
    {moved : Cell Δ (without L index) V} (fronted : Cells.Fronted cells index moved rest)
    (cell : moved = ⟨stat, F.toDrawFamily, param, place, statistic⟩)
    (observes : PartialRenaming.renameOption (observation.rename (frontAt L index)) dropHead = some behind)
    (behindSafe : Safe behind Measure.Set.univ)
    (absorbs : F.Absorbs) :
    Frame.Restates .refl (.cons .refl) ⟨L, cells, reads⟩ (Phrase.score weight)
      ⟨V :: without L index,
        .cons (movedCell F place statistic (residualOf Δ) (behind.subst (splitImages (without L index)))) rest,
        .cons (weightReading F place statistic (residualOf Δ) (behind.subst (splitImages (without L index))))
          (reads.rename (frontAt L index) id)⟩
      (Phrase.score (.var .head)) := fun safe => by
  subst cell
  obtain ⟨fronts, entries⟩ := Front.Cells.Fronted.same fronted (reads := reads) safe
  obtain ⟨safe₀, laws⟩ := restates_read (ScoresAt.front scores fun _ => safe)
    (readsHead_front readsAt) observes behindSafe absorbs fronts
  refine ⟨safe₀, fun statementSafe => ?_⟩
  obtain ⟨sourceSafe, law⟩ := laws statementSafe
  exact ⟨sourceSafe, fun residual => by rw [entries residual]; exact law residual⟩

end RePPL.Inference.Marginal.Frame.Through
