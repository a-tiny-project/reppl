module

public import RePPL.Ch.Meaning.Declared.Generate.AttemptSafe
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.AttemptLaw

open Probability Probability.QuasiBorel Meaning.Fold.Laws Meaning.Space.Monad Meaning.Safe.Rules Meaning.Space.Operations Meaning.Safe.Meaning Meaning.Space Meaning.Safe.Promote Meaning.Space.Types Meaning.Safe.Values

@[trust_claim] theorem accepted_apply {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context .prob (.sum .unit result))
    (sourceSafe : Safe source Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (Surface.Derived.Declared.Attempt.accepted source)
        (AttemptSafe.accepted_safe sourceSafe) input =
      SFinite.bind (SFinite.ofProbability (meaning source sourceSafe input))
        (SFinite.rejectFailure (space .unit) (SFinite.unit (space result))) := by
  let tail : Syntax.Core.Code (.sum .unit result :: context) .sfin result :=
    .sumCases (.var .head) .fail (.lift (.ret (.var .head)))
  have tailSafe : Safe tail Measure.Set.univ :=
    sumCases_safe_everywhere (Safe.var _) Safe.failOn (Safe.lift (Safe.ret (Safe.var _)))
  refine (bind_embed_everywhere source tail (Safe.bind sourceSafe tailSafe) sourceSafe tailSafe
      input).trans
    ?_
  apply SFinite.bind_congr rfl
  intro value
  change meaning tail tailSafe (value, input) = _
  have casesEqual := sumCases_everywhere
    (.var (.head : Syntax.Core.Var (.sum .unit result :: context) (.sum .unit result)))
    (.fail : Syntax.Core.Code (.unit :: .sum .unit result :: context) .sfin result)
    (.lift (.ret (.var .head))) tailSafe (Safe.var _) Safe.failOn
    (Safe.lift (Safe.ret (Safe.var _))) (value, input)
  cases value with
  | inl rejected =>
      cases rejected
      refine casesEqual.trans ?_
      simp only [var_apply, lookup, Space.first, sumCases_apply]
      exact fail_apply Safe.failOn _
  | inr value =>
      refine casesEqual.trans ?_
      simp only [var_apply, lookup, Space.first, sumCases_apply]
      have returned := lift_ret_apply (context := result :: .sum .unit result :: context)
        (.var .head) (Safe.lift (Safe.ret (Safe.var _))) (Safe.var _) (value, (.inr value, input))
      simpa only [var_apply, lookup, Space.first, SFinite.rejectFailure, Space.copair, Hom.apply,
        Sum.elim] using returned

@[trust_claim] theorem optionBind_embed {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context .prob (.sum .unit first))
    (body : Syntax.Core.Code (first :: context) .prob (.sum .unit result))
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    SFinite.ofProbability (meaning (Surface.Derived.Declared.Attempt.optionBind source body)
        (AttemptSafe.optionBind_safe sourceSafe bodySafe) input) =
      SFinite.bind (SFinite.ofProbability (meaning source sourceSafe input))
        (SFinite.propagateFailure (Hom.comp (Laws.embed .prob (space (.sum .unit result)))
          (Hom.comp (meaning body bodySafe)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input))))) := by
  let mapping : Syntax.Binding.Renaming (first :: context) (first :: .sum .unit first :: context) :=
    Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (.sum .unit first))
  have renamed := Safe.rename body mapping bodySafe
  let tail : Syntax.Core.Code (.sum .unit first :: context) .prob (.sum .unit result) :=
    .sumCases (.var .head) (.ret (.inl .unit)) (body.rename mapping)
  have tailSafe : Safe tail Measure.Set.univ :=
    sumCases_safe_everywhere (Safe.var _) (Safe.ret (Safe.inl Safe.unit)) renamed
  refine (bind_embed_everywhere source tail (Safe.bind sourceSafe tailSafe) sourceSafe tailSafe
      input).trans
    ?_
  apply SFinite.bind_congr rfl
  intro value
  have casesEqual := sumCases_everywhere
    (.var (.head : Syntax.Core.Var (.sum .unit first :: context) (.sum .unit first)))
    (.ret (.inl .unit) : Syntax.Core.Code (.unit :: .sum .unit first :: context) .prob
      (.sum .unit result))
    (body.rename mapping) tailSafe (Safe.var _) (Safe.ret (Safe.inl Safe.unit)) renamed
    (value, input)
  refine (congrArg (Laws.embed .prob (space (.sum .unit result))).apply casesEqual).trans ?_
  cases value with
  | inl rejected =>
      cases rejected
      simp only [var_apply, lookup, Space.first, sumCases_apply]
      rw [ret_everywhere_of _ _ (Safe.inl Safe.unit), Laws.embed_unit, inl_apply _ _ Safe.unit,
        unit_apply]
      rfl
  | inr value =>
      simp only [var_apply, lookup, Space.first, sumCases_apply]
      exact congrArg (Laws.embed .prob (space (.sum .unit result))).apply
        (rename_at body bodySafe mapping renamed (value, (.inr value, input)) (value, input)
          (fun boundVar => by cases boundVar <;> rfl))

@[trust_claim] theorem accepted_optionBind {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} (source : Syntax.Core.Code context .prob (.sum .unit first))
    (body : Syntax.Core.Code (first :: context) .prob (.sum .unit result))
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning
        (Surface.Derived.Declared.Attempt.accepted
          (Surface.Derived.Declared.Attempt.optionBind source body))
        (AttemptSafe.accepted_safe (AttemptSafe.optionBind_safe sourceSafe bodySafe)) input =
      SFinite.bind
        (meaning (Surface.Derived.Declared.Attempt.accepted source)
          (AttemptSafe.accepted_safe sourceSafe) input)
        (Hom.comp
          (meaning (Surface.Derived.Declared.Attempt.accepted body)
            (AttemptSafe.accepted_safe bodySafe))
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) := by
  rw [accepted_apply (Surface.Derived.Declared.Attempt.optionBind source body)
      (AttemptSafe.optionBind_safe sourceSafe bodySafe) input,
    optionBind_embed source body sourceSafe bodySafe input, SFinite.discardFailure_bind,
    accepted_apply source sourceSafe input]
  apply SFinite.bind_congr rfl
  intro value
  exact (accepted_apply body bodySafe (value, input)).symm

theorem accepted_rename {source target : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (code : Syntax.Core.Code source .prob (.sum .unit result))
    (mapping : Syntax.Binding.Renaming source target) :
    (Surface.Derived.Declared.Attempt.accepted code).rename mapping =
      Surface.Derived.Declared.Attempt.accepted (code.rename mapping) :=
  rfl

theorem _root_.RePPL.Ch.Surface.Derived.Declared.Attempt.AttemptCoalgebra.accepted_rename
    {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} {seed : Syntax.Type.Ty}
    {source target : Syntax.Core.Ctx}
    (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed source)
    (mapping : Syntax.Binding.Renaming source target) :
    (coalgebra.accepted).rename mapping = (coalgebra.rename mapping).accepted := by
  funext sort
  exact AttemptLaw.accepted_rename (coalgebra sort) (Syntax.Binding.Renaming.lift mapping)

@[trust_claim] theorem accepted_some {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (value : Syntax.Core.Val context result) (safe : Safe value Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Surface.Derived.Declared.Attempt.accepted (.ret (.inr value)))
        (AttemptSafe.accepted_safe (Safe.ret (Safe.inr safe))) input =
      meaning (.lift (.ret value)) (Safe.lift (Safe.ret safe)) input := by
  rw [accepted_apply _ (Safe.ret (Safe.inr safe)) input, ret_everywhere_of _ _ (Safe.inr safe)]
  change SFinite.bind (SFinite.ofProbability (Probability.pure (space (.sum .unit result))
    (meaning (.inr value) (Safe.inr safe) input))) _ = _
  rw [SFinite.ofProbability_pure, inr_apply _ _ safe]
  have pureBound := SFinite.pure_bind (Sum.inr (meaning value safe input))
    (SFinite.rejectFailure (space .unit) (SFinite.unit (space result)))
  exact pureBound.trans (lift_ret_apply value (Safe.lift (Safe.ret safe)) safe input).symm

@[trust_claim] theorem accepted_bind_correct {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} (source : Syntax.Core.Code context .prob (.sum .unit first))
    (body : Syntax.Core.Code (first :: context) .prob (.sum .unit result))
    (source' : Syntax.Core.Code context .sfin first)
    (body' : Syntax.Core.Code (first :: context) .sfin result)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (sourceSafe' : Safe source' Measure.Set.univ) (bodySafe' : Safe body' Measure.Set.univ)
    (input : (environment context).Carrier)
    (sources : meaning (Surface.Derived.Declared.Attempt.accepted source)
        (AttemptSafe.accepted_safe sourceSafe) input = meaning source' sourceSafe' input)
    (bodies : ∀ value,
      meaning (Surface.Derived.Declared.Attempt.accepted body) (AttemptSafe.accepted_safe bodySafe)
          (value, input) = meaning body' bodySafe' (value, input)) :
    meaning
        (Surface.Derived.Declared.Attempt.accepted
          (Surface.Derived.Declared.Attempt.optionBind source body))
        (AttemptSafe.accepted_safe (AttemptSafe.optionBind_safe sourceSafe bodySafe)) input =
      meaning (.bind source' body') (Safe.bind sourceSafe' bodySafe') input := by
  refine (accepted_optionBind source body sourceSafe bodySafe input).trans ?_
  refine Eq.trans ?_
    (bind_embed_everywhere source' body' (Safe.bind sourceSafe' bodySafe') sourceSafe' bodySafe'
      input).symm
  exact SFinite.bind_congr sources bodies

@[trust_claim] theorem accepted_none {context : Syntax.Core.Ctx} (result : Syntax.Type.Ty)
    (input : (environment context).Carrier) :
    meaning
        (Surface.Derived.Declared.Attempt.accepted
          (.ret (.inl .unit) : Syntax.Core.Code context .prob (.sum .unit result)))
        (AttemptSafe.accepted_safe (Safe.ret (Safe.inl Safe.unit))) input =
      SFinite.zero (space result) := by
  rw [accepted_apply _ (Safe.ret (Safe.inl Safe.unit)) input,
    ret_everywhere_of _ _ (Safe.inl Safe.unit)]
  change SFinite.bind (SFinite.ofProbability (Probability.pure (space (.sum .unit result))
    (meaning (.inl (right := result) (.unit (context := context))) (Safe.inl Safe.unit) input))) _ = _
  rw [SFinite.ofProbability_pure, inl_apply _ _ Safe.unit, unit_apply]
  exact SFinite.pure_bind (domain := space (.sum .unit result)) (Sum.inl ())
    (SFinite.rejectFailure (space .unit) (SFinite.unit (space result)))

@[trust_claim] theorem accepted_cases_correct {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} (value : Syntax.Core.Val context (.sum left right))
    (valueSafe : Safe value Measure.Set.univ)
    (first : Syntax.Core.Code (left :: context) .prob (.sum .unit result))
    (second : Syntax.Core.Code (right :: context) .prob (.sum .unit result))
    (first' : Syntax.Core.Code (left :: context) .sfin result)
    (second' : Syntax.Core.Code (right :: context) .sfin result)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (firstSafe' : Safe first' Measure.Set.univ) (secondSafe' : Safe second' Measure.Set.univ)
    (input : (environment context).Carrier)
    (firstCorrect : ∀ bound,
      meaning (Surface.Derived.Declared.Attempt.accepted first)
          (AttemptSafe.accepted_safe firstSafe) (bound, input) =
        meaning first' firstSafe' (bound, input))
    (secondCorrect : ∀ bound,
      meaning (Surface.Derived.Declared.Attempt.accepted second)
          (AttemptSafe.accepted_safe secondSafe) (bound, input) =
        meaning second' secondSafe' (bound, input)) :
    meaning (Surface.Derived.Declared.Attempt.accepted (.sumCases value first second))
        (AttemptSafe.accepted_safe (sumCases_safe_everywhere valueSafe firstSafe secondSafe))
        input =
      meaning (.sumCases value first' second')
        (sumCases_safe_everywhere valueSafe firstSafe' secondSafe') input := by
  rw [accepted_apply _ (sumCases_safe_everywhere valueSafe firstSafe secondSafe) input,
    sumCases_everywhere _ _ _ _ valueSafe firstSafe secondSafe,
    sumCases_everywhere _ _ _ _ valueSafe firstSafe' secondSafe', sumCases_apply, sumCases_apply]
  cases meaning value valueSafe input with
  | inl bound =>
      exact (accepted_apply first firstSafe (bound, input)).symm.trans (firstCorrect bound)
  | inr bound =>
      exact (accepted_apply second secondSafe (bound, input)).symm.trans (secondCorrect bound)

end RePPL.Ch.Meaning.Declared.Generate.AttemptLaw
