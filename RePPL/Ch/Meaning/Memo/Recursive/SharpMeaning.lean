module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Recursive.Sharp

@[expose] public section

set_option autoImplicit false

/-!
# Meaning of the adapted fetch and swap

`maskedFetch` turns `rankFix`'s masked handle (`Again`) into a store-passing
`Fetch`: at a lower-ranked call where `Again` returns `Probability.map Sum.inr
law`, `maskedFetch` binds `law` into `shown` (`maskedFetch_inr`), and at any
other call where `Again` returns `blankLaw` (`unit .prob _ (Sum.inl ())`),
`maskedFetch` returns `(Sum.inl (), store)` (`maskedFetch_inl`). `Sharpens`
transports safety and meaning across `missSwap` by `Safe.rename` and
`Safe.Meaning.rename_at`.
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding Translate

variable {key result rankTy : Ty}

/-- Whether a key is ranked below a bound. -/
def Below (order : RankType rankTy) (rank : Val [key] rankTy)
    (rankSafe : Safe rank Measure.Set.univ)
    (bound point : (Space.Types.space key).Carrier) : Prop :=
  (order.order Carrier.Base.base).lt
    (rankValue order (Safe.Meaning.meaning rank rankSafe (point, ())))
    (rankValue order (Safe.Meaning.meaning rank rankSafe (bound, ())))

theorem fetchRank_safe (rank : Val [key] rankTy) (rankSafe : Safe rank Measure.Set.univ) :
    Safe (fetchRank (result := result) rank) Measure.Set.univ :=
  rankAt_safe rank rankSafe (Safe.projectFirst (Safe.var _))

theorem fetchRank_apply (rank : Val [key] rankTy) (rankSafe : Safe rank Measure.Set.univ)
    (state : (Space.Types.space (FetchState key result)).Carrier) :
    Safe.Meaning.meaning (fetchRank (result := result) rank) (fetchRank_safe rank rankSafe) (state, ()) =
      Safe.Meaning.meaning rank rankSafe (state.1, ()) :=
  let headVar : Var [FetchState key result] (FetchState key result) := .head
  let headSafe := Safe.var headVar
  (rankAt_apply rank rankSafe (Safe.projectFirst headSafe) (state, ())).trans
    (congrArg (fun k => Safe.Meaning.meaning rank rankSafe (k, ()))
      ((Safe.Rules.projectFirst_apply _ _ headSafe (state, ())).trans
        (congrArg Prod.fst (Safe.Values.var_apply headVar headSafe (state, ())))))

/-- What a shown value returns: the value shown, with its store. -/
def showCode : Code [.product result (Store key result)] .prob
    (.product (.sum .unit result) (Store key result)) := ch% reply ⊢ pure (inr reply.1, reply.2)

theorem showCode_safe : Safe (showCode (key := key) (result := result)) Measure.Set.univ :=
  Safe.ret (Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _)))

/-- Showing a fetched value, as a kernel. -/
noncomputable def shown : Hom (Space.Types.space (.product result (Store key result)))
    (SFinite.object (Space.Types.space (.product (.sum .unit result) (Store key result)))) :=
  Hom.comp (Space.Monad.Laws.embed .prob _)
    (Hom.comp (Safe.Meaning.meaning (showCode (key := key) (result := result)) showCode_safe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ ())))

theorem shown_apply (outcome : (Space.Types.space (.product result (Store key result))).Carrier) :
    shown (key := key) outcome =
      SFinite.pure _ ((Sum.inr outcome.1, outcome.2) :
        (Space.Types.space (.product (.sum .unit result) (Store key result))).Carrier) := by
  have pairSafe : Safe (.pair (.inr (left := .unit) (.projectFirst (.var .head)))
      (.projectSecond (.var .head)) : Val [.product result (Store key result)] _) Measure.Set.univ :=
    Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))
  refine (Sound.ret_embed _ showCode_safe pairSafe (outcome, ())).trans ?_
  rw [Safe.Rules.pair_apply _ _ pairSafe (Safe.inr (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _)),
    Safe.Rules.inr_apply _ _ (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  rfl

theorem maskedFetchBody_safe {context : Ctx} (again : Var context (Again key result)) :
    Safe (Phrase.bind (.force (.app (.var (.tail again)) (.var .head)))
      (.sumCases (.var .head)
        (.ret (.pair (.inl .unit) (.projectSecond (.var (.tail (.tail .head))))))
        (.ret (.pair (.inr (.projectFirst (.var .head))) (.projectSecond (.var .head))))) :
      Code (FetchState key result :: context) .prob
        (.product (.sum .unit result) (Store key result))) Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _
    (Safe.force (Safe.app (Safe.var _) (Safe.var _)))
    (Sound.sumCases_safe (Safe.var _)
      (Safe.ret (Safe.pair (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _))))
      (Safe.ret (Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _)))
        (Safe.projectSecond (Safe.var _)))))

theorem maskedFetch_safe {context : Ctx} (again : Var context (Again key result)) :
    Safe (maskedFetch again) Measure.Set.univ :=
  Safe.lam (Safe.thunk (maskedFetchBody_safe again))

theorem maskedFetch_inr {context : Ctx} (again : Var context (Again key result))
    (input : (Space.Types.environment context).Carrier)
    (argument : (Space.Types.space (FetchState key result)).Carrier)
    (law : (Space.Monad.laws .prob (Space.Types.space (.product result (Store key result)))).Carrier)
    (answered :
      (show Hom (Space.Types.space (FetchState key result))
          (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product result (Store key result))))) from
        Space.Types.lookup again input) argument =
      Space.Ranking.wrapResult .prob (.product result (Store key result)) law) :
    Space.Monad.Laws.embed .prob _
      ((show Hom (Space.Types.space (FetchState key result))
          (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) (Store key result)))) from
        Safe.Meaning.meaning (maskedFetch again) (maskedFetch_safe again) input) argument) =
      SFinite.bind (Space.Monad.Laws.embed .prob _ law) shown := by
  have callSafe : Safe (Phrase.force (.app (.var (.tail again)) (.var .head)) :
      Code (FetchState key result :: context) .prob _) Measure.Set.univ :=
    Safe.force (Safe.app (Safe.var _) (Safe.var _))
  have leftPairSafe : Safe (Phrase.pair (.inl (right := result) .unit)
      (.projectSecond (.var (.tail (.tail .head)))) :
      Val (.unit :: .sum .unit (.product result (Store key result)) :: FetchState key result :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _))
  have rightPairSafe : Safe (Phrase.pair (.inr (left := .unit) (.projectFirst (.var .head)))
      (.projectSecond (.var .head)) :
      Val (.product result (Store key result) ::
        .sum .unit (.product result (Store key result)) :: FetchState key result :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))
  have casesSafe := Sound.sumCases_safe (Safe.var (.head : Var
      (.sum .unit (.product result (Store key result)) :: FetchState key result :: context) _))
    (Safe.ret leftPairSafe) (Safe.ret rightPairSafe)
  have bodySafe := maskedFetchBody_safe again
  refine (congrArg (Space.Monad.Laws.embed .prob _).toFun
    ((Safe.Values.lam_apply _ (maskedFetch_safe again) (Safe.thunk bodySafe) input argument).trans
      (Safe.Values.thunk_apply _ (Safe.thunk bodySafe) bodySafe (argument, input)))).trans ?_
  refine (Safe.Meaning.bind_embed_everywhere _ _ bodySafe callSafe casesSafe (argument, input)).trans ?_
  have callMeaning : Safe.Meaning.meaning (.force (.app (.var (.tail again)) (.var .head))) callSafe
      (argument, input) = Space.Ranking.wrapResult .prob (.product result (Store key result)) law := by
    rw [Safe.Values.force_apply _ callSafe (Safe.app (Safe.var _) (Safe.var _)),
      Safe.Values.app_apply _ _ (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    exact answered
  rw [callMeaning]
  show SFinite.bind (SFinite.ofProbability (QuasiBorel.Probability.map _ law)) _ = _
  rw [SFinite.ofProbability_map, SFinite.bind_map]
  refine SFinite.bind_congr rfl fun outcome => ?_
  show Space.Monad.Laws.embed .prob _
    (Safe.Meaning.meaning _ casesSafe (Sum.inr outcome, argument, input)) = shown outcome
  refine (congrArg (Space.Monad.Laws.embed .prob _).toFun
    (Safe.Meaning.sumCases_everywhere _ _ _ casesSafe (Safe.var _)
      (Safe.ret leftPairSafe) (Safe.ret rightPairSafe) (Sum.inr outcome, argument, input))).trans ?_
  rw [Space.Operations.sumCases_apply, Safe.Values.var_apply]
  change Space.Monad.Laws.embed .prob _
    (Safe.Meaning.meaning _ (Safe.ret rightPairSafe) (outcome, Sum.inr outcome, argument, input)) =
    shown outcome
  rw [Sound.ret_embed _ (Safe.ret rightPairSafe) rightPairSafe, shown_apply,
    Safe.Rules.pair_apply _ _ rightPairSafe (Safe.inr (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _)),
    Safe.Rules.inr_apply _ _ (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply]
  rfl

theorem maskedFetch_inl {context : Ctx} (again : Var context (Again key result))
    (input : (Space.Types.environment context).Carrier)
    (argument : (Space.Types.space (FetchState key result)).Carrier)
    (blocked :
      (show Hom (Space.Types.space (FetchState key result))
          (Space.Monad.laws .prob (Space.Types.space (.sum .unit (.product result (Store key result))))) from
        Space.Types.lookup again input) argument =
      Space.Ranking.blankLaw .prob (.product result (Store key result))) :
    Space.Monad.Laws.embed .prob _
      ((show Hom (Space.Types.space (FetchState key result))
          (Space.Monad.laws .prob (Space.Types.space (.product (.sum .unit result) (Store key result)))) from
        Safe.Meaning.meaning (maskedFetch again) (maskedFetch_safe again) input) argument) =
      SFinite.pure _ (Sum.inl (), argument.2) := by
  have callSafe : Safe (Phrase.force (.app (.var (.tail again)) (.var .head)) :
      Code (FetchState key result :: context) .prob _) Measure.Set.univ :=
    Safe.force (Safe.app (Safe.var _) (Safe.var _))
  have leftPairSafe : Safe (Phrase.pair (.inl (right := result) .unit)
      (.projectSecond (.var (.tail (.tail .head)))) :
      Val (.unit :: .sum .unit (.product result (Store key result)) :: FetchState key result :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _))
  have rightPairSafe : Safe (Phrase.pair (.inr (left := .unit) (.projectFirst (.var .head)))
      (.projectSecond (.var .head)) :
      Val (.product result (Store key result) ::
        .sum .unit (.product result (Store key result)) :: FetchState key result :: context) _)
      Measure.Set.univ :=
    Safe.pair (Safe.inr (Safe.projectFirst (Safe.var _))) (Safe.projectSecond (Safe.var _))
  have casesSafe := Sound.sumCases_safe (Safe.var (.head : Var
      (.sum .unit (.product result (Store key result)) :: FetchState key result :: context) _))
    (Safe.ret leftPairSafe) (Safe.ret rightPairSafe)
  have bodySafe := maskedFetchBody_safe again
  refine (congrArg (Space.Monad.Laws.embed .prob _).toFun
    ((Safe.Values.lam_apply _ (maskedFetch_safe again) (Safe.thunk bodySafe) input argument).trans
      (Safe.Values.thunk_apply _ (Safe.thunk bodySafe) bodySafe (argument, input)))).trans ?_
  refine (Safe.Meaning.bind_embed_everywhere _ _ bodySafe callSafe casesSafe (argument, input)).trans ?_
  have callMeaning : Safe.Meaning.meaning (.force (.app (.var (.tail again)) (.var .head))) callSafe
      (argument, input) = Space.Ranking.blankLaw .prob (.product result (Store key result)) := by
    rw [Safe.Values.force_apply _ callSafe (Safe.app (Safe.var _) (Safe.var _)),
      Safe.Values.app_apply _ _ (Safe.app (Safe.var _) (Safe.var _)) (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    exact blocked
  rw [callMeaning]
  have pureEq : SFinite.bind
      (Space.Monad.Laws.embed .prob _
        (Space.Ranking.blankLaw .prob (.product result (Store key result))))
      (Hom.comp (Space.Monad.Laws.embed .prob _)
        (Hom.comp (Safe.Meaning.meaning _ casesSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (argument, input))))) =
      Space.Monad.Laws.embed .prob _
        (Safe.Meaning.meaning _ casesSafe (Sum.inl (), argument, input)) :=
    (congrArg (fun law => SFinite.bind law _)
      (Space.Laws.embed_unit
        (domain := Space.Types.space (.sum .unit (.product result (Store key result))))
        .prob (Sum.inl ()))).trans (SFinite.pure_bind _ _)
  refine pureEq.trans ?_
  refine (congrArg (Space.Monad.Laws.embed .prob _).toFun
    (Safe.Meaning.sumCases_everywhere _ _ _ casesSafe (Safe.var _)
      (Safe.ret leftPairSafe) (Safe.ret rightPairSafe) (Sum.inl (), argument, input))).trans ?_
  rw [Space.Operations.sumCases_apply, Safe.Values.var_apply]
  change Space.Monad.Laws.embed .prob _
    (Safe.Meaning.meaning _ (Safe.ret leftPairSafe) ((), Sum.inl (), argument, input)) = _
  rw [Sound.ret_embed _ (Safe.ret leftPairSafe) leftPairSafe,
    Safe.Rules.pair_apply _ _ leftPairSafe (Safe.inl Safe.unit) (Safe.projectSecond (Safe.var _)),
    Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply,
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
  rfl

theorem Sharpens.safe {source target : Ctx} {swap : Renaming source target}
    {grade : Grade} {ty : Ty} {code : Code source grade ty} {step : Code target grade ty}
    (sharpens : Sharpens swap code step) (codeSafe : Safe code Measure.Set.univ) :
    Safe step Measure.Set.univ :=
  sharpens ▸ Safe.rename code swap codeSafe

theorem Sharpens.meaning_miss {base : Ctx} {ty : Ty}
    {code : Code (Store key result :: key :: Fetch key result :: base) .prob ty}
    {step : Code (missContext base key result) .prob ty}
    (sharpens : Sharpens missSwap code step)
    (codeSafe : Safe code Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (store : (Space.Types.space (Store key result)).Carrier)
    (point : (Space.Types.space key).Carrier)
    (fetch : (Space.Types.space (Fetch key result)).Carrier)
    (state : (Space.Types.space (FetchState key result)).Carrier)
    (again : (Space.Types.space (Again key result)).Carrier)
    (input : (Space.Types.environment base).Carrier) :
    Safe.Meaning.meaning step stepSafe (store, point, fetch, (), state, again, input) =
      Safe.Meaning.meaning code codeSafe (store, point, fetch, input) := by
  have renSafe := Safe.rename code missSwap codeSafe
  rw [← Safe.Meaning.meaning_congr renSafe stepSafe sharpens]
  exact Safe.Meaning.rename_at code codeSafe missSwap renSafe _ _ fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail b1 =>
        cases b1 with
        | head => rfl
        | tail b2 =>
            cases b2 with
            | head => rfl
            | tail b3 => rfl

end RePPL.Ch.Meaning.Memo.Recursive
