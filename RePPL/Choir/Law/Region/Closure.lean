module
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Ch.Meaning.Reading.GradeCoherence
public import RePPL.Choir.Law.Region.Build
public import RePPL.Choir.Law.Region.Bind
public import RePPL.Choir.Law.Region.Cases
public import RePPL.Choir.Law.Region.Superposition
public import RePPL.Choir.Law.Region.Product
public import RePPL.Choir.Law.Region.Normalize
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.FirstOrder.MemoCache RePPL.Ch.Meaning.FirstOrder.MemoProduct RePPL.Ch.Meaning.FirstOrder.ProductRead RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Cast RePPL.Ch.Meaning.Safe.Compare RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Safe.List RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Normalize RePPL.Ch.Meaning.Safe.Promote RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Safe.Relation RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Safe.Tactic RePPL.Ch.Meaning.Safe.TacticAttr RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Laws RePPL.Ch.Meaning.Space.Memo RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Relation RePPL.Ch.Meaning.Space.Renaming RePPL.Ch.Meaning.Space.Support RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Traversal RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Values RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Surface.Derived.Retry RePPL.Ch.Surface.Derived.RetryWithin RePPL.Ch.Meaning.Space.Comparison
open Probability Probability.QuasiBorel

private theorem _root_.RePPL.Choir.Dialect.Region.false_of_not_true {value : Bool}
    (holds : (!value) = true) : value = false := by
  cases value <;> simp_all

/-- A recognized categorical call has the same answer as its primitive law.
Its supported source supplies independent weight safety on fallback lanes. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_called {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    (call : RePPL.Distributions.Categorical.Code.Call phrase)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg))
    (sourceAllowed : Dialect.Region.supported phrase = true)
    (densityAllowed : Dialect.Region.suspends density = false) :
    Dialect.Region.Answers phrase density (Dialect.Region.called call density) := by
  obtain ⟨count, nonzero, weights, rfl, same⟩ := call
  cases eq_of_heq same
  letI := nonzero
  have weightsAllowed : Dialect.Region.suspends weights = false := by
    change (!Dialect.Region.suspends weights && _) = true at sourceAllowed
    exact Dialect.Region.false_of_not_true ((Bool.and_eq_true _ _).mp sourceAllowed).1
  exact Dialect.Region.answers_categorical_weights count nonzero weights density weightsAllowed
    densityAllowed

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.answers_calledLifted {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    (call : Dialect.Region.LiftedCall phrase)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg))
    (sourceAllowed : Dialect.Region.supported phrase = true)
    (densityAllowed : Dialect.Region.suspends density = false) :
    Dialect.Region.Answers phrase density (Dialect.Region.calledLifted call density) := by
  obtain ⟨count, nonzero, weights, rfl, original, same, coherent, weightsAllowed⟩ := call
  cases eq_of_heq same
  intro scope sourceSafe densitySafe
  have probabilitySafe := coherent.safe sourceSafe
  obtain ⟨massSafe, samplerSafe, equation⟩ :=
    Dialect.Region.answers_categorical_weights count nonzero weights density (weightsAllowed sourceAllowed)
      densityAllowed scope probabilitySafe densitySafe
  refine ⟨massSafe, samplerSafe, fun input => ?_⟩
  exact (congrArg (SFinite.weight (Dialect.Region.densityAt density scope densitySafe input))
      (coherent.embed sourceSafe probabilitySafe input)).trans
    (equation input)

/-- Every successful internal construction answers its source on arbitrary
regions after the authoritative source and density admission checks. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.buildUnchecked_answers :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)) →
      Dialect.Region.supported phrase = true →
      Dialect.Region.suspends density = false →
      {built : Dialect.Region.Built context (Dialect.Region.produces judgment)} →
      Dialect.Region.buildUnchecked phrase density = some built →
      Dialect.Region.Answers phrase density built
  | _, _, .ret value, density, _, _, _, found => by
      cases found
      exact Dialect.Region.answers_ret value density
  | _, _, .score weight, density, _, _, _, found => by
      cases found
      exact Dialect.Region.answers_score weight density
  | _, _, .lift body, density, allowed, densityAllowed, _, found =>
      Dialect.Region.answers_lift body density _
        (buildUnchecked_answers body density allowed densityAllowed found)
  | _, _, .prim .uniform arguments, density, _, _, _, found => by
      obtain ⟨outer, dropped, rfl⟩ := Option.map_eq_some_iff.mp found
      exact Dialect.Region.answers_ignored (Phrase.prim .uniform arguments) density outer dropped
  | _, _, .prim (.require _) _, _, _, _, _, found => by cases found
  | _, _, .bind (left := left) (first := first) source body, density, allowed, densityAllowed,
      _, found =>
      match left, first, source, body, Code.totalView source with
      | _, _, .normalizeTotal region, continuation, .total _ => by
          change (match Code.okTail? continuation with
            | none => false
            | some _ => Dialect.Region.supported region) = true at allowed
          cases projection : Code.okTail? continuation with
          | none => rw [projection] at allowed; cases allowed
          | some view =>
              have regionAllowed : Dialect.Region.supported region = true := by
                simpa only [projection] using allowed
              have regionAnswers (innerDensity : Val _ (.real .nonneg)) (innerAllowed :
                Dialect.Region.suspends innerDensity = false) {built : Dialect.Region.Built _
                  _} (innerFound : Dialect.Region.buildUnchecked region innerDensity = some built) :
                  Dialect.Region.Answers region innerDensity built :=
                buildUnchecked_answers region innerDensity regionAllowed innerAllowed innerFound
              obtain ⟨rfl, rfl, code⟩ := view.down
              cases eq_of_heq code
              change Dialect.Region.buildUnchecked (Code.normalizeOk region) density = some _ at found
              rw [Dialect.Region.buildUnchecked_normalizeOk] at found
              obtain ⟨tilted, tiltedFound, untiltedMap⟩ := Option.bind_eq_some_iff.mp found
              obtain ⟨untilted, untiltedFound, same⟩ := Option.map_eq_some_iff.mp untiltedMap
              cases same
              exact Dialect.Region.answers_normalizeOk region density tilted untilted regionAllowed
                densityAllowed
                (Dialect.Region.buildUnchecked_supported region density regionAllowed densityAllowed
                  tiltedFound)
                (Dialect.Region.buildUnchecked_supported region Dialect.Region.one regionAllowed rfl
                  untiltedFound)
                (regionAnswers density densityAllowed tiltedFound)
                (regionAnswers Dialect.Region.one rfl untiltedFound)
      | _, _, source, body, .plain plain => by
          have originalAllowed := allowed
          rw [Dialect.Region.supported_bind_plain source body plain] at allowed
          have parts := (Bool.and_eq_true _ _).mp allowed
          rw [Dialect.Region.buildUnchecked_bind_plain source body density plain] at found
          rcases Dialect.Region.recognized_cases found with ⟨call, rfl⟩ | ⟨call, rfl⟩ | found
          · exact Dialect.Region.answers_called call density originalAllowed densityAllowed
          · exact Dialect.Region.answers_calledLifted call density originalAllowed densityAllowed
          · obtain ⟨continued, bodyFound, sourceBind⟩ := Option.bind_eq_some_iff.mp found
            obtain ⟨started, sourceFound, same⟩ := Option.bind_eq_some_iff.mp sourceBind
            cases same
            have bodyGenerated := Dialect.Region.buildUnchecked_supported body _ parts.2
              ((Dialect.Region.suspends_rename _ _).trans densityAllowed) bodyFound
            exact Dialect.Region.answers_bind source body density continued started parts.1 parts.2
              (buildUnchecked_answers body _ parts.2
                ((Dialect.Region.suspends_rename _ _).trans densityAllowed) bodyFound)
              (buildUnchecked_answers source continued.1 parts.1 bodyGenerated.1 sourceFound)
  | _, _, .sumCases (left := left) (right := right) scrutinee first second,
      density, allowed, densityAllowed, _, found => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      have branches := (Bool.and_eq_true _ _).mp parts.2
      obtain ⟨leftBuilt, leftFound, rightBind⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨rightBuilt, rightFound, same⟩ := Option.bind_eq_some_iff.mp rightBind
      cases same
      exact Dialect.Region.answers_sumCases scrutinee first second density leftBuilt rightBuilt
        branches.1 branches.2
        (buildUnchecked_answers first _ branches.1
          ((Dialect.Region.suspends_rename _ _).trans densityAllowed) leftFound)
        (buildUnchecked_answers second _ branches.2
          ((Dialect.Region.suspends_rename _ _).trans densityAllowed) rightFound)
  | context, _, .superpose (index := index) (result := result) countable body,
      density, allowed, densityAllowed, _, found => by
      have bodyAnswers (innerDensity : Val (result :: index :: context)
        (.real .nonneg)) (innerAllowed : Dialect.Region.suspends innerDensity = false) {built :
        Dialect.Region.Built (index :: context) result} (innerFound : Dialect.Region.buildUnchecked
            body innerDensity = some built) : Dialect.Region.Answers body innerDensity built :=
        buildUnchecked_answers body innerDensity allowed innerAllowed innerFound
      cases countable <;> try cases found
      rename_i shape
      cases shape with
      | nil => cases found
      | cons count rest =>
          cases rest with
          | cons _ _ => cases found
          | nil =>
              change (if nonzero : count = 0 then none else _) = _ at found
              split at found
              · cases found
              · rename_i nonzero
                obtain ⟨built, bodyFound, rfl⟩ := Option.map_eq_some_iff.mp found
                exact Dialect.Region.answers_superpose count nonzero body density built allowed
                  densityAllowed
                  (bodyAnswers _ ((Dialect.Region.suspends_rename _ _).trans densityAllowed)
                    bodyFound)
  | _, _, .vmap values body, density, allowed, densityAllowed, _, found => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      obtain ⟨outer, dropped, bodyMap⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨built, bodyFound, rfl⟩ := Option.map_eq_some_iff.mp bodyMap
      exact Dialect.Region.answers_vmap values body density outer dropped built
        (Dialect.Region.false_of_not_true parts.1) parts.2
        (buildUnchecked_answers body Dialect.Region.one parts.2 rfl bodyFound)
  | _, _, .var _, _, allowed, _, _, _ | _, _, .unit, _, allowed, _, _, _
  | _, _, .atomEq _ _, _, allowed, _, _, _ | _, _, .indexEq _ _, _, allowed, _, _, _
  | _, _, .indexArith _ _ _, _, allowed, _, _, _
  | _, _, .literal _ _, _, allowed, _, _, _ | _, _, .pair _ _, _, allowed, _, _, _
  | _, _, .projectFirst _, _, allowed, _, _, _ | _, _, .projectSecond _, _, allowed, _, _, _
  | _, _, .inl _, _, allowed, _, _, _ | _, _, .inr _, _, allowed, _, _, _
  | _, _, .valueSumCases _ _ _, _, allowed, _, _, _ | _, _, .lam _, _, allowed, _, _, _
  | _, _, .app _ _, _, allowed, _, _, _ | _, _, .ite _ _ _, _, allowed, _, _, _
  | _, _, .nullary _, _, allowed, _, _, _ | _, _, .unary _ _, _, allowed, _, _, _
  | _, _, .binary _ _ _, _, allowed, _, _, _ | _, _, .reduce _ _ _, _, allowed, _, _, _
  | _, _, .tabulate _, _, allowed, _, _, _ | _, _, .tensorIndex _ _, _, allowed, _, _, _
  | _, _, .dotGeneral _ _ _ _ _, _, allowed, _, _, _
  | _, _, .scatterAdd _ _ _ _, _, allowed, _, _, _
  | _, _, .thunk _, _, allowed, _, _, _
  | _, _, .argsNil, _, allowed, _, _, _
  | _, _, .argsCons _ _, _, allowed, _, _, _ | _, _, .mem _ _, _, allowed, _, _, _
  | _, _, .memRec _ _ _ _, _, allowed, _, _, _ | _, _, .force _, _, allowed, _, _, _
  | _, _, .promote _, _, allowed, _, _, _
  | _, _, .fail, _, allowed, _, _, _ | _, _, .fix _ _, _, allowed, _, _, _
  | _, _, .rankFix _ _ _ _, _, allowed, _, _, _
  | _, _, .foldM _ _ _, _, allowed, _, _, _
  | _, _, .normalizeTotal _, _, allowed, _, _, _ => (Bool.false_ne_true allowed).elim
termination_by structural _ _ phrase => phrase

/-- The authoritative checked builder supplies its weighted answer on every
safe caller region. Zero mass requires no separate positivity premise. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.build_answers {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg))
    (built : Dialect.Region.Built context (Dialect.Region.produces judgment))
    (found : Dialect.Region.build phrase density = some built) :
    Dialect.Region.Answers phrase density built := by
  have checks := Dialect.Region.build_supported found
  apply Dialect.Region.buildUnchecked_answers phrase density checks.1 checks.2
  simpa only [Dialect.Region.build, checks.1, checks.2, Bool.not_false, Bool.and_self,
    ↓reduceIte] using found

end RePPL.Choir.Region
