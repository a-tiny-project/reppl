module

public import RePPL.Choir.Law.Region.Generated
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning

private theorem _root_.RePPL.Choir.Dialect.Region.bound {α β : Type} {option : Option α}
    {next : α → Option β} {result : β} (found : option.bind next = some result) :
    ∃ value, option = some value ∧ next value = some result := by
  cases option with
  | none => cases found
  | some value => exact ⟨value, rfl, found⟩

private theorem _root_.RePPL.Choir.Dialect.Region.mapped {α β : Type} {option : Option α}
    {next : α → β} {result : β} (found : option.map next = some result) :
    ∃ value, option = some value ∧ next value = result := by
  cases option with
  | none => cases found
  | some value => exact ⟨value, rfl, Option.some.inj found⟩

private theorem _root_.RePPL.Choir.Dialect.Region.false_of_not_true {value : Bool}
    (holds : (!value) = true) : value = false := by
  cases value <;> simp_all

/-- Every successful internal construction, after the public fragment checks,
generates a supported mass and sampler. No source-support argument is used to
discard a lane of a generated categorical draw. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.buildUnchecked_supported :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)) →
      Dialect.Region.supported phrase = true →
      Dialect.Region.suspends density = false →
      {built : Dialect.Region.Built context (Dialect.Region.produces judgment)} →
      Dialect.Region.buildUnchecked phrase density = some built →
      Dialect.Region.BuiltSupported built
  | _, _, .ret value, density, allowed, densityAllowed, _, found => by
      cases found
      exact ⟨Dialect.Region.suspends_instantiate _ _ densityAllowed
          (Dialect.Region.false_of_not_true allowed),
        allowed⟩
  | _, _, .score weight, density, allowed, densityAllowed, _, found => by
      cases found
      have instantiated :=
        Dialect.Region.suspends_instantiate density Phrase.unit densityAllowed rfl
      exact ⟨by
          simp only [Dialect.Region.suspends, Dialect.Region.false_of_not_true allowed,
            instantiated, Bool.false_or],
        rfl⟩
  | _, _, .lift body, density, allowed, densityAllowed, _, found =>
      buildUnchecked_supported body density allowed densityAllowed found
  | _, _, .prim .uniform arguments, density, allowed, densityAllowed, _, found => by
      obtain ⟨outer, dropped, rfl⟩ := Dialect.Region.mapped found
      exact ⟨Dialect.Region.ignored_supported densityAllowed dropped, allowed⟩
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
              have regionGenerated (innerDensity : Val _ (.real .nonneg)) (innerAllowed :
                Dialect.Region.suspends innerDensity = false) {built : Dialect.Region.Built _
                  _} (innerFound : Dialect.Region.buildUnchecked region innerDensity = some built) :
                  Dialect.Region.BuiltSupported built :=
                buildUnchecked_supported region innerDensity regionAllowed innerAllowed innerFound
              obtain ⟨rfl, rfl, code⟩ := view.down
              cases eq_of_heq code
              change Dialect.Region.buildUnchecked (Code.normalizeOk region) density = some _ at found
              rw [Dialect.Region.buildUnchecked_normalizeOk] at found
              obtain ⟨tilted, tiltedFound, untiltedMap⟩ := Dialect.Region.bound found
              obtain ⟨untilted, untiltedFound, same⟩ := Dialect.Region.mapped untiltedMap
              cases same
              exact Dialect.Region.normalized_supported tilted untilted
                (regionGenerated density densityAllowed tiltedFound)
                (regionGenerated Dialect.Region.one rfl untiltedFound)
      | _, _, source, body, .plain plain => by
          have originalAllowed := allowed
          rw [Dialect.Region.supported_bind_plain source body plain] at allowed
          have parts := (Bool.and_eq_true _ _).mp allowed
          rw [Dialect.Region.buildUnchecked_bind_plain source body density plain] at found
          rcases Dialect.Region.recognized_cases found with ⟨call, rfl⟩ | ⟨call, rfl⟩ | found
          · exact Dialect.Region.called_supported call density originalAllowed densityAllowed
          · exact Dialect.Region.calledLifted_supported call density originalAllowed densityAllowed
          · obtain ⟨continued, bodyFound, sourceBind⟩ := Dialect.Region.bound found
            obtain ⟨started, sourceFound, same⟩ := Dialect.Region.bound sourceBind
            cases same
            have bodyAllowed := buildUnchecked_supported body _ parts.2
              ((Dialect.Region.suspends_rename _ _).trans densityAllowed) bodyFound
            have sourceAllowed :=
              buildUnchecked_supported source continued.1 parts.1 bodyAllowed.1 sourceFound
            exact ⟨sourceAllowed.1, by
              rw [Dialect.Region.supported_bind_plain started.2 continued.2
                  (Dialect.Region.supported_plain started.2 sourceAllowed.2)]
              simp only [sourceAllowed.2, bodyAllowed.2, Bool.and_self]⟩
  | _, _, .sumCases (left := left) (right := right) scrutinee first second,
      density, allowed, densityAllowed, _, found => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      have branches := (Bool.and_eq_true _ _).mp parts.2
      obtain ⟨leftBuilt, leftFound, rightBind⟩ := Dialect.Region.bound found
      obtain ⟨rightBuilt, rightFound, same⟩ := Dialect.Region.bound rightBind
      cases same
      have leftAllowed := buildUnchecked_supported first _ branches.1
        ((Dialect.Region.suspends_rename _ _).trans densityAllowed) leftFound
      have rightAllowed := buildUnchecked_supported second _ branches.2
        ((Dialect.Region.suspends_rename _ _).trans densityAllowed) rightFound
      exact ⟨by
          simp only [Dialect.Region.suspends, Dialect.Region.false_of_not_true parts.1,
            leftAllowed.1, rightAllowed.1, Bool.false_or],
        by
          simp only [Dialect.Region.supported, parts.1, leftAllowed.2, rightAllowed.2,
            Bool.and_self]⟩
  | context, _, .superpose (index := index) (result := result) countable body,
      density, allowed, densityAllowed,
      _, found => by
      have bodyGenerated (innerDensity : Val (result :: index :: context)
        (.real .nonneg)) (innerAllowed : Dialect.Region.suspends innerDensity = false) {built :
        Dialect.Region.Built (index :: context) result} (innerFound : Dialect.Region.buildUnchecked
            body innerDensity = some built) : Dialect.Region.BuiltSupported built :=
        buildUnchecked_supported body innerDensity allowed innerAllowed innerFound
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
              · obtain ⟨built, bodyFound, rfl⟩ := Dialect.Region.mapped found
                exact Dialect.Region.superposition_supported _ _ _
                  (bodyGenerated _ ((Dialect.Region.suspends_rename _ _).trans densityAllowed)
                    bodyFound)
  | _, _, .vmap values body, density, allowed, densityAllowed, _, found => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      obtain ⟨outer, dropped, bodyMap⟩ := Dialect.Region.bound found
      obtain ⟨built, bodyFound, rfl⟩ := Dialect.Region.mapped bodyMap
      exact Dialect.Region.product_supported values outer built
        (Dialect.Region.false_of_not_true parts.1)
        (Dialect.Region.ignored_supported densityAllowed dropped)
        (buildUnchecked_supported body Dialect.Region.one parts.2 rfl bodyFound)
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

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.build_generated {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    {density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)}
    {built : Dialect.Region.Built context (Dialect.Region.produces judgment)}
    (found : Dialect.Region.build phrase density = some built) :
    Dialect.Region.BuiltSupported built := by
  have checks := Dialect.Region.build_supported found
  apply Dialect.Region.buildUnchecked_supported phrase density checks.1 checks.2
  simpa only [Dialect.Region.build, checks.1, checks.2, Bool.not_false, Bool.and_self,
    ↓reduceIte] using found

/-- Construction derives mass safety on any region; the caller does not
supply a global reading of the generated expression. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.build_mass_safe {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    {density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)}
    {built : Dialect.Region.Built context (Dialect.Region.produces judgment)}
    (found : Dialect.Region.build phrase density = some built) (scope : Safe.Region context) :
    Safe built.1 scope :=
  Dialect.Region.value_safe built.1 (Dialect.Region.build_generated found).1 scope

/-- Construction derives sampler safety even at zero mass and on lanes the
original source did not visit. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.build_sampler_safe {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    {density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)}
    {built : Dialect.Region.Built context (Dialect.Region.produces judgment)}
    (found : Dialect.Region.build phrase density = some built) (scope : Safe.Region context) :
    Safe built.2 scope :=
  Dialect.Region.code_safe built.2 (Dialect.Region.build_generated found).2 scope

end RePPL.Choir.Region
