module

public import RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed.Step
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed.Cache
public import RePPL.Ch.Meaning.Memo.Translate.Typed.Closed
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Space.Types FirstOrder.MemoCache Data Indexed.Cache

attribute [local instance low] Classical.propDecidable

variable {shape : Shape} {result : Ty} {base : Ctx} (ops : IndexedStore shape result)
  (firstOrder : Syntax.FirstOrder result)
  {body : Code (.index shape :: base) .prob result} (bodySafe : Safe body Measure.Set.univ)

@[expose] noncomputable def model : Model (carried ops) base where
  realize env := Hom.comp ((Closed.model (.index shape) firstOrder bodySafe).realize env) (Hom.comp toCache ops.view)
  world _ := {
    le := fun s t => Sound.storeWorld.le (toCache (ops.view s)) (toCache (ops.view t))
    refl := fun s => Sound.storeWorld.refl (toCache (ops.view s))
    trans := fun h k => Sound.storeWorld.trans h k }
  admits _ := True

theorem normalized : ∀ env s, Measure.Measure.IsProbability ((model ops firstOrder bodySafe).realize env s).val :=
  fun env s => Closed.normalized (.index shape) firstOrder bodySafe env (toCache (ops.view s))

@[trust_claim] theorem reads : Reads (model ops firstOrder bodySafe) (reader ops body) := by
  intro source target hole key key' found keySafe keySafe' safe outSafe input _ s family related
    observed k k' resumes
  let env := Sound.lowered hole input
  let i := Safe.Meaning.meaning key' keySafe' input
  let law := Sound.tableLaw (.index shape) firstOrder body bodySafe env
  have sourceAt := Sound.readAt_apply safe keySafe (Related.table hole s input family related)
    (Related.kept_meaning related found keySafe keySafe')
  have sourceRun : Simulate.sourceRun ((model ops firstOrder bodySafe).realize env)
      (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (readAt hole key) safe) family)) k s =
      SFinite.bind law (Sound.readKernel (.index shape) (toCache (ops.view s)) i k) := by
    refine Sound.read_overlay (.index shape) law (toCache (ops.view s)) i k
      (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (readAt hole key) safe) family))
      fun table => ?_
    exact congrArg (SFinite.pure _) (sourceAt table)
  have resume (value : (space result).Carrier) (next : (space ops.Store).Carrier)
      (grows : Sound.storeWorld.le (toCache (ops.view s)) (toCache (ops.view next))) :
      k' (value, next) = Sound.observe (.index shape) law k (value, toCache (ops.view next)) := by
    refine (Eq.symm (resumes (Hom.constant _ _ value) value next grows ((V.pure _ _ _ _ _).mpr rfl))).trans ?_
    exact Sound.observe_overlay (.index shape) law k value (toCache (ops.view next))
  refine sourceRun.trans (Eq.symm ?_)
  change SFinite.bind (Sound.targetAt (reader ops body hole key') (reader_safe bodySafe keySafe') input s) k' = _
  rw [reader_bind ops bodySafe hole keySafe']
  cases held : ops.view s i with
  | inr value =>
      rw [Sum.elim_inr, resume value s (Sound.storeWorld.refl _)]
      apply Sound.read_kernel_hit
      rw [read_toCache, held]
      rfl
  | inl absent =>
      cases absent
      rw [Sum.elim_inl]
      have miss : Keyed.cacheRead (Sound.entries (toCache (ops.view s))) i = .inr () := by
        rw [read_toCache, held]
        rfl
      refine Sound.read_kernel_miss (.index shape) firstOrder body bodySafe env k miss
        (fun value => toCache (Fold.TabulateM.written (ops.view s) i (.inr value))) (read_written (ops.view s) i held) fun value => ?_
      change k' (value, updated ops s i value) = _
      have grows : Sound.storeWorld.le (toCache (ops.view s)) (toCache (ops.view (updated ops s i value))) := by
        rw [view_updated]
        exact extends_on_miss (ops.view s) i held value
      rw [resume _ _ grows, view_updated]

include firstOrder in
theorem total : Total (reader ops body) (Safe body Measure.Set.univ) := fun safe =>
  ⟨model ops firstOrder safe, reads ops firstOrder safe, fun _ => True.intro, normalized ops firstOrder safe⟩

theorem realize_empty (input : (environment base).Carrier) :
    (model ops firstOrder bodySafe).realize input
        (Safe.Meaning.meaning (ops.initial (context := base)) ops.initial_safe input) =
      Sound.tableLaw (.index shape) firstOrder body bodySafe input := by
  rw [ops.initial_apply]
  change (Closed.model (.index shape) firstOrder bodySafe).realize input
    (toCache (ops.view (Safe.Meaning.meaning ops.empty ops.emptySafe ()))) = _
  rw [ops.view_empty]
  change (Closed.model (.index shape) firstOrder bodySafe).realize input (toCache (emptyVal (shape := shape) (result := result))) = _
  rw [toCache_empty, Closed.realize_nil]

end RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed
