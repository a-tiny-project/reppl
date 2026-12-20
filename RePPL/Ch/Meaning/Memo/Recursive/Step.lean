module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Recursive.SharpMeaning

@[expose] public section

set_option autoImplicit false

/-!
# What a fetch's step means

On a held key the step returns the held value with the store unchanged
(`fetchStep_hit`); on a missing key it binds `maskedFetch`, the key, and the
store, runs its body, and appends the key with the value the body returns
(`fetchStep_miss`, `appended_apply`).
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Translate FirstOrder.MemoCache

attribute [local instance] Classical.propDecidable

variable {base : Ctx} {key result : Ty} (keyed : Key key)

/-- A value with its store, the store extended by the value at a key. -/
def appendCode : Val [.product result (Store key result), key] (.product result (Store key result)) :=
  ch% key, reply ⊢ (reply.1, appendAt reply.2 (key, reply.1))

theorem appendCode_safe : Safe (appendCode (key := key) (result := result)) Measure.Set.univ :=
  Safe.pair (Safe.projectFirst (Safe.var _))
    (Cache.appendAt_safe (Safe.projectSecond (Safe.var _))
      (Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _))))

/-- Appending the value at a key to the store beside it. -/
noncomputable def appended (point : (Space.Types.space key).Carrier) :
    Hom (Space.Types.space (.product result (Store key result)))
      (Space.Types.space (.product result (Store key result))) :=
  Hom.comp (Safe.Meaning.meaning appendCode appendCode_safe)
    (Space.pair (Hom.identity _) (Hom.constant _ _ (point, ())))

theorem appended_apply (point : (Space.Types.space key).Carrier)
    (value : (Space.Types.space result).Carrier) (store : (Space.Types.space (Store key result)).Carrier) :
    appended point (value, store) =
      (value, FirstOrder.List.encode (element := .product key result)
        (List.append (FirstOrder.List.decode (element := .product key result) store)
          [((point, value) : (Space.Types.space (.product key result)).Carrier)])) := by
  show Safe.Meaning.meaning appendCode appendCode_safe ((value, store), point, ()) = _
  unfold appendCode
  rw [Safe.Rules.pair_apply _ _ appendCode_safe (Safe.projectFirst (Safe.var _))
      (Cache.appendAt_safe (Safe.projectSecond (Safe.var _))
        (Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _)))),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply,
    Safe.Values.appendAt_apply _ _ _ (Safe.projectSecond (Safe.var _))
      (Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _))),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Rules.pair_apply _ _ (Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _))) (Safe.var _)
      (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

variable {step : Code (missContext base key result) .prob (.product result (Store key result))}

theorem fetchMiss_safe (stepSafe : Safe step Measure.Set.univ) :
    Safe (Phrase.bind (Code.ret (maskedFetch (.tail (.tail .head))))
      (Phrase.bind (Code.ret (.projectFirst (.var (.tail (.tail .head)))))
        (Phrase.bind (Code.ret (.projectSecond (.var (.tail (.tail (.tail .head))))))
          (Phrase.bind step
            (Code.ret (.pair (.projectFirst (.var .head))
              (appendAt (.projectSecond (.var .head))
                (.pair (.var (.tail (.tail .head))) (.projectFirst (.var .head)))))))))
      : Code (.unit :: FetchState key result :: Again key result :: base) .prob
          (.product result (Store key result))) Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _ (Safe.ret (maskedFetch_safe _))
    (Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectFirst (Safe.var _)))
      (Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.projectSecond (Safe.var _)))
        (Safe.Meaning.bind_safe _ _ stepSafe
          (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _))
            (Cache.appendAt_safe (Safe.projectSecond (Safe.var _))
              (Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _)))))))))

theorem fetchStep_safe (stepSafe : Safe step Measure.Set.univ) : Safe (fetchStep keyed step) Measure.Set.univ :=
  Sound.sumCases_safe
    (Cache.Keyed.lookupAt_safe keyed (Safe.projectFirst (Safe.var _))
      (Safe.projectSecond (Safe.var _)))
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))
    (fetchMiss_safe stepSafe)

theorem fetchStep_hit (stepSafe : Safe step Measure.Set.univ) (point : (Space.Types.space key).Carrier)
    (store : (Space.Types.space (Store key result)).Carrier)
    (again : (Space.Types.space (Again key result)).Carrier) (input : (Space.Types.environment base).Carrier)
    (held : (Space.Types.space result).Carrier)
    (hit : Keyed.cacheRead (FirstOrder.List.decode (element := .product key result) store) point = Sum.inl held) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning (fetchStep keyed step) (fetchStep_safe keyed stepSafe)
        ((point, store), (again, input))) = SFinite.pure _ (held, store) := by
  have scrutineeSafe := Cache.Keyed.lookupAt_safe keyed (result := result)
    (Safe.projectFirst (Safe.var (.head : Var (FetchState key result :: Again key result :: base)
      (FetchState key result))))
    (Safe.projectSecond (Safe.var (.head : Var (FetchState key result :: Again key result :: base)
      (FetchState key result))))
  have heldSafe : Safe (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))) :
      Code (result :: FetchState key result :: Again key result :: base) .prob _) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  refine (congrArg (fun law => Space.Monad.Laws.embed .prob _ law)
    (Safe.Meaning.sumCases_everywhere _ _ _ (fetchStep_safe keyed stepSafe) scrutineeSafe
      heldSafe (fetchMiss_safe stepSafe) _)).trans ?_
  rw [Space.Operations.sumCases_apply, Cache.Keyed.lookupAt_apply keyed _ _ scrutineeSafe
    (Safe.projectFirst (Safe.var _)) (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  split
  case h_2 value found => exact absurd (found.symm.trans hit) (fun same => by cases same)
  case h_1 value found =>
  cases (Sum.inl.inj (found.symm.trans hit) : value = held)
  rw [Sound.ret_embed _ heldSafe (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))),
    Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

theorem fetchStep_miss (stepSafe : Safe step Measure.Set.univ) (point : (Space.Types.space key).Carrier)
    (store : (Space.Types.space (Store key result)).Carrier)
    (again : (Space.Types.space (Again key result)).Carrier) (input : (Space.Types.environment base).Carrier)
    (miss : Keyed.cacheRead (FirstOrder.List.decode (element := .product key result) store) point = Sum.inr ()) :
    Space.Monad.Laws.embed .prob _
      (Safe.Meaning.meaning (fetchStep keyed step) (fetchStep_safe keyed stepSafe)
        ((point, store), (again, input))) =
      SFinite.bind
        (Space.Monad.Laws.embed .prob _
          (Safe.Meaning.meaning step stepSafe
            (store, point,
              Safe.Meaning.meaning
                (maskedFetch (.tail (.tail .head) :
                  Var (.unit :: FetchState key result :: Again key result :: base) (Again key result)))
                (maskedFetch_safe _) ((), (point, store), again, input),
              (), (point, store), again, input)))
        (Hom.comp (SFinite.unit _) (appended point)) := by
  have scrutineeSafe := Cache.Keyed.lookupAt_safe keyed (result := result)
    (Safe.projectFirst (Safe.var (.head : Var (FetchState key result :: Again key result :: base)
      (FetchState key result))))
    (Safe.projectSecond (Safe.var (.head : Var (FetchState key result :: Again key result :: base)
      (FetchState key result))))
  have heldSafe : Safe (Code.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))) :
      Code (result :: FetchState key result :: Again key result :: base) .prob _) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))
  refine (congrArg (fun law => Space.Monad.Laws.embed .prob _ law)
    (Safe.Meaning.sumCases_everywhere _ _ _ (fetchStep_safe keyed stepSafe) scrutineeSafe
      heldSafe (fetchMiss_safe stepSafe) _)).trans ?_
  rw [Space.Operations.sumCases_apply, Cache.Keyed.lookupAt_apply keyed _ _ scrutineeSafe
    (Safe.projectFirst (Safe.var _)) (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  split
  case h_1 value found => exact absurd (found.symm.trans miss) (fun same => by cases same)
  case h_2 value found =>
  change Unit at value
  cases value
  have fetchSafe : Safe (Code.ret (maskedFetch (.tail (.tail .head))) :
      Code (.unit :: FetchState key result :: Again key result :: base) .prob (Fetch key result))
      Measure.Set.univ :=
    Safe.ret (maskedFetch_safe _)
  have keySafe : Safe (Code.ret (.projectFirst (.var (.tail (.tail .head)))) :
      Code (Fetch key result :: .unit :: FetchState key result :: Again key result :: base) .prob key)
      Measure.Set.univ :=
    Safe.ret (Safe.projectFirst (Safe.var _))
  have storeSafe : Safe (Code.ret (.projectSecond (.var (.tail (.tail (.tail .head))))) :
      Code (key :: Fetch key result :: .unit :: FetchState key result :: Again key result :: base) .prob
        (Store key result))
      Measure.Set.univ :=
    Safe.ret (Safe.projectSecond (Safe.var _))
  have entrySafe : Safe (Val.pair (.var (.tail (.tail .head))) (.projectFirst (.var .head)) :
      Val (.product result (Store key result) :: missContext base key result) (.product key result))
      Measure.Set.univ :=
    Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _))
  have extendedSafe : Safe (appendAt (.projectSecond (.var .head)) (.pair (.var (.tail (.tail .head)))
      (.projectFirst (.var .head))) :
      Val (.product result (Store key result) :: missContext base key result) (Store key result))
      Measure.Set.univ :=
    Cache.appendAt_safe (Safe.projectSecond (Safe.var _)) entrySafe
  have returnedSafe : Safe (Val.pair (.projectFirst (.var .head)) (appendAt (.projectSecond (.var .head))
      (.pair (.var (.tail (.tail .head))) (.projectFirst (.var .head)))) :
      Val (.product result (Store key result) :: missContext base key result) _) Measure.Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var _)) extendedSafe
  have lastSafe := Safe.Meaning.bind_safe _ _ stepSafe (Safe.ret returnedSafe)
  have thirdSafe := Safe.Meaning.bind_safe _ _ storeSafe lastSafe
  have secondSafe := Safe.Meaning.bind_safe _ _ keySafe thirdSafe
  refine (Safe.Meaning.bind_embed_everywhere _ _ (fetchMiss_safe stepSafe) fetchSafe secondSafe _).trans ?_
  rw [Sound.ret_embed _ fetchSafe (maskedFetch_safe _), SFinite.pure_bind]
  refine (Safe.Meaning.bind_embed_everywhere _ _ secondSafe keySafe thirdSafe _).trans ?_
  rw [Sound.ret_embed _ keySafe (Safe.projectFirst (Safe.var _)), SFinite.pure_bind]
  refine (Safe.Meaning.bind_embed_everywhere _ _ thirdSafe storeSafe lastSafe _).trans ?_
  rw [Sound.ret_embed _ storeSafe (Safe.projectSecond (Safe.var _)), SFinite.pure_bind]
  refine (Safe.Meaning.bind_embed_everywhere _ _ lastSafe stepSafe (Safe.ret returnedSafe) _).trans ?_
  refine SFinite.bind_congr ?_ fun outcome => ?_
  · simp only [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Values.var_apply]
    rfl
  · obtain ⟨value, after⟩ := outcome
    show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning _ (Safe.ret returnedSafe) ((value, after), _)) =
      SFinite.pure _ (appended point (value, after))
    rw [Sound.ret_embed _ (Safe.ret returnedSafe) returnedSafe, appended_apply,
      Safe.Rules.pair_apply _ _ returnedSafe (Safe.projectFirst (Safe.var _)) extendedSafe,
      Safe.Values.appendAt_apply _ _ extendedSafe (Safe.projectSecond (Safe.var _)) entrySafe,
      Safe.Rules.pair_apply _ _ entrySafe (Safe.var _) (Safe.projectFirst (Safe.var _))]
    simp only [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Values.var_apply]
    rfl

end RePPL.Ch.Meaning.Memo.Recursive
