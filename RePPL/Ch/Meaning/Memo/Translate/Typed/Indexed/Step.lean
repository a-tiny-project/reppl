module

public import RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed.Reader
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding Space.Types Safe.Meaning Data

variable {shape : Shape} {result : Ty} {base source target : Ctx}
  (ops : IndexedStore shape result)

@[expose] noncomputable def updated (s : (space ops.Store).Carrier) (i : Shape.Index shape) :
    Hom (space result) (space ops.Store) :=
  Hom.comp (meaning ops.put ops.putSafe) (Space.pair (Hom.identity _) (Hom.constant _ _ (i, s, ())))

theorem view_updated (s : (space ops.Store).Carrier) (i : Shape.Index shape)
    (v : (space result).Carrier) :
    ops.view (updated ops s i v) = Fold.TabulateM.written (ops.view s) i (.inr v) :=
  ops.view_put s i v

private theorem read_at (s : (space ops.Store).Carrier) (i : Shape.Index shape)
    (input : (environment target).Carrier) :
    meaning (ops.read.rename (target := .index shape :: ops.Store :: target)
      (Renaming.lift (Renaming.lift Renaming.empty))) (Safe.rename _ _ ops.readSafe) (i, s, input) =
    ops.view s i := by
  rw [ops.view_apply]
  refine rename_at _ _ _ _ _ _ ?_
  intro ty bound
  cases bound with
  | head => rfl
  | tail rest => cases rest with
    | head => rfl
    | tail impossible => nomatch impossible

private theorem put_at (s : (space ops.Store).Carrier) (i : Shape.Index shape)
    (input : (environment target).Carrier) (v : (space result).Carrier) :
    meaning (ops.put.rename (insert ops (target := target))) (Safe.rename _ _ ops.putSafe)
      (v, (), i, s, input) = updated ops s i v := by
  refine rename_at ops.put ops.putSafe (insert ops) _ _ (v, i, s, ()) ?_
  intro ty bound
  cases bound with
  | head => rfl
  | tail rest => cases rest with
    | head => rfl
    | tail next => cases next with
      | head => rfl
      | tail impossible => nomatch impossible

variable {body : Code (.index shape :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)
  (hole : Hole (carried ops) base source target)

private theorem miss_at (s : (space ops.Store).Carrier) (i : Shape.Index shape)
    (input : (environment target).Carrier) :
    Space.Monad.Laws.embed .prob (space (.product result ops.Store))
        (meaning (miss ops body hole) (miss_safe bodySafe) ((), i, s, input)) =
      SFinite.bind (Space.Monad.Laws.embed .prob (space result)
        (meaning body bodySafe (i, Sound.lowered hole input)))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (updated ops s i))) := by
  have drawn := Safe.rename body (draw ops hole) bodySafe
  have wrote := Safe.rename ops.put (insert ops (target := target)) ops.putSafe
  have done := Safe.ret (Safe.pair (Safe.var (.head (ty := result))) wrote)
  refine (bind_embed_everywhere _ _ (miss_safe bodySafe) drawn done ((), i, s, input)).trans ?_
  rw [rename_at body bodySafe (draw ops hole) drawn ((), i, s, input)
      (i, Sound.lowered hole input) (by
        intro ty bound
        cases bound with
        | head => rfl
        | tail other => exact (Space.Traversal.lookup_assemble (fun {_} v => lookup (hole.lower v)) other input).symm)]
  refine SFinite.bind_congr rfl fun v => ?_
  refine (Sound.ret_embed _ done (Safe.pair (Safe.var _) wrote) (v, (), i, s, input)).trans ?_
  erw [Safe.Rules.pair_apply _ _ _ (Safe.var _) wrote, Safe.Values.var_apply, put_at ops]
  rfl

@[trust_claim] theorem reader_bind {key : Val target (.index shape)} (keySafe : Safe key Measure.Set.univ)
    (s : (space ops.Store).Carrier) (input : (environment target).Carrier)
    {observed : Space SFinite.realSource}
    (k : Hom (space (.product result ops.Store)) (SFinite.object observed)) :
    let i := meaning key keySafe input
    SFinite.bind (Sound.targetAt (reader ops body hole key) (reader_safe bodySafe keySafe) input s) k =
      Sum.elim (fun _ => SFinite.bind
        (Space.Monad.Laws.embed .prob (space result) (meaning body bodySafe (i, Sound.lowered hole input)))
        (Hom.comp k (Space.pair (Hom.identity _) (updated ops s i))))
        (fun v => k (v, s)) (ops.view s i) := by
  intro i
  have keyHeld := Safe.rename key (Renaming.weaken ops.Store) keySafe
  change SFinite.bind (Space.Monad.Laws.embed .prob (space (.product result ops.Store))
    (meaning (reader ops body hole key) (reader_safe bodySafe keySafe) (s, input))) _ = _
  unfold reader
  erw [bind_embed_everywhere _ _ _ (Safe.ret keyHeld) (fetch_safe bodySafe), SFinite.bind_assoc,
    Sound.ret_embed _ _ keyHeld, weaken key keySafe, SFinite.pure_bind]
  change SFinite.bind (Space.Monad.Laws.embed .prob (space (.product result ops.Store))
    (meaning (fetch ops body hole) (fetch_safe bodySafe) (i, s, input))) _ = _
  unfold fetch
  erw [sumCases_everywhere _ _ _ _ (Safe.rename _ _ ops.readSafe) (miss_safe bodySafe) hit_safe,
    Space.Operations.sumCases_apply, read_at ops]
  cases held : ops.view s i with
  | inl absent =>
      cases absent
      erw [Sum.elim_inl, miss_at ops bodySafe hole, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun _ => ?_
      exact SFinite.pure_bind _ _
  | inr value =>
      erw [Sum.elim_inr, Sound.ret_embed _ _ (Safe.pair (Safe.var _) (Safe.var _)), SFinite.pure_bind,
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
      rfl

end RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed
