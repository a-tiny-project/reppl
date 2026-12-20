module

public import RePPL.Choir.Lower.Thunk
public import RePPL.Ch.Meaning.Rewrite
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

/-! Inlining statically known thunks preserves safety and meaning on every
caller region. The substituted original supplies the safety premise; no global
reading or safety assumption on unvisited continuation points is needed. -/

set_option autoImplicit false

namespace RePPL.Choir.Law.Thunk.Inline

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Rewrite RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

/-- Plain syntax supplies safety on every region, including at higher type.
The result is constructed from the syntax by the safety rules, from each
child's safety everywhere, rather than assumed globally. -/
@[trust_claim] theorem safe_of_plain {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ forces,
      Lower.Thunk.plain phrase forces = true → ∀ scope : Region context, Safe phrase scope := by
  induction phrase with
  | var | unit | literal | nullary | argsNil => intros; safe
  | lift | mem | memRec | promote | fail | fix | rankFix | foldM | normalizeTotal =>
      intro forces allowed
      cases allowed
  | unary _ _ childIH
  | projectFirst _ childIH
  | projectSecond _ childIH
  | inl _ childIH
  | inr _ childIH
  | reduce _ _ _ childIH
  | ret _ childIH
  | prim _ _ childIH
  | score _ childIH
  | roll _ childIH
  | unroll _ _ childIH =>
      intro forces allowed scope
      have childSafe := childIH forces allowed Measure.Set.univ
      safe
  | binary _ _ _ leftIH rightIH
  | atomEq _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH
  | indexArith _ _ _ leftIH rightIH
  | pair _ _ leftIH rightIH
  | app _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH
  | dotGeneral _ _ _ _ _ leftIH rightIH
  | argsCons _ _ leftIH rightIH
  | fold _ _ _ leftIH rightIH =>
      intro forces allowed scope
      have parts := (Bool.and_eq_true _ _).mp allowed
      have leftSafe := leftIH forces parts.1 Measure.Set.univ
      have rightSafe := rightIH forces parts.2 Measure.Set.univ
      safe
  | lam _ childIH | tabulate _ childIH | superpose _ _ childIH =>
      intro forces allowed scope
      have childSafe := childIH forces allowed Measure.Set.univ
      safe
  | valueSumCases _ _ _ firstIH secondIH thirdIH
  | ite _ _ _ firstIH secondIH thirdIH
  | scatterAdd _ _ _ _ firstIH secondIH thirdIH
  | sumCases _ _ _ firstIH secondIH thirdIH =>
      intro forces allowed scope
      have parts := (Bool.and_eq_true _ _).mp allowed
      have branches := (Bool.and_eq_true _ _).mp parts.2
      have firstSafe := firstIH forces parts.1 Measure.Set.univ
      have secondSafe := secondIH forces branches.1 Measure.Set.univ
      have thirdSafe := thirdIH forces branches.2 Measure.Set.univ
      safe
  | bind source body sourceIH bodyIH =>
      intro forces allowed scope
      have parts := (Bool.and_eq_true _ _).mp allowed
      exact bind_safe source body (sourceIH forces parts.1 scope) (bodyIH forces parts.2 _)
  | vmap values body valuesIH bodyIH =>
      intro forces allowed scope
      have parts := (Bool.and_eq_true _ _).mp allowed
      have valuesSafe := valuesIH forces parts.1 Measure.Set.univ
      have bodySafe := bodyIH forces parts.2 Measure.Set.univ
      safe
  | thunk body bodyIH =>
      intro forces allowed scope
      exact Safe.thunk (bodyIH false allowed scope)
  | force value valueIH =>
      intro forces allowed scope
      have parts := (Bool.and_eq_true _ _).mp allowed
      exact Safe.force (valueIH forces parts.2 scope)

/-- A force of a conditional refines to a code case on the conditional's
injection, whose branches run what each selected value's force refines to. On
a region the case reads its left branch exactly where the condition holds,
beside the unit payload, so each weakened branch reads the region where the
conditional selects it. -/
@[trust_claim] theorem force_ite_lawRefines {context : Ctx} {grade : Grade} {result : Ty}
    (condition : Val context .bool) (first second : Val context (.thunk grade result))
    {onFirst onSecond : Code context grade result}
    (firstRefines : LawRefines (.force first) onFirst)
    (secondRefines : LawRefines (.force second) onSecond) :
    LawRefines (Phrase.force (Phrase.ite condition first second))
      (Phrase.sumCases
        (Phrase.ite condition (Phrase.inl (right := .unit) Phrase.unit)
          (Phrase.inr (left := .unit) Phrase.unit))
        (onFirst.weaken .unit) (onSecond.weaken .unit)) := by
  intro region safe
  have iteSafe := safe.force_child
  have conditionSafe := iteSafe.ite_condition
  obtain ⟨firstSafe, firstSame⟩ := firstRefines _ (Safe.force iteSafe.ite_first)
  obtain ⟨secondSafe, secondSame⟩ := secondRefines _ (Safe.force iteSafe.ite_second)
  have scrutineeSafe : Safe
      (Phrase.ite condition (Phrase.inl (right := .unit) Phrase.unit)
        (Phrase.inr (left := .unit) Phrase.unit))
      region := Safe.iteOn conditionSafe (Safe.inl Safe.unit) (Safe.inr Safe.unit)
  have whenTrue : ∀ point,
      meaningOn condition region conditionSafe point = true →
        meaningOn _ region scrutineeSafe point = Sum.inl () := fun point holds =>
          (iteOn_true condition _ _ scrutineeSafe conditionSafe (Safe.inl Safe.unit) point
              holds).trans
            ((inlOn_apply _ _ Safe.unit _).trans (congrArg Sum.inl (unitOn_apply _ _)))
  have whenFalse : ∀ point,
      meaningOn condition region conditionSafe point = false →
        meaningOn _ region scrutineeSafe point = Sum.inr () := fun point holds =>
          (iteOn_false condition _ _ scrutineeSafe conditionSafe (Safe.inr Safe.unit) point
              holds).trans
            ((inrOn_apply _ _ Safe.unit _).trans (congrArg Sum.inr (unitOn_apply _ _)))
  have firstProjects : ∀ point,
      region.leftCases (meaningOn _ region scrutineeSafe) point →
        (region.restrict (region.holds (meaningOn condition region conditionSafe))) point.2 := by
    rintro point ⟨member, tagged⟩
    refine ⟨member, ?_⟩
    cases holds : meaningOn condition region conditionSafe ⟨point.2, member⟩
    · rw [whenFalse _ holds] at tagged
      cases tagged
    · exact holds
  have secondProjects : ∀ point,
      region.rightCases (meaningOn _ region scrutineeSafe) point →
        (region.restrict
            (Measure.Set.complement (region.holds (meaningOn condition region conditionSafe))))
          point.2 := by
    rintro point ⟨member, tagged⟩
    refine ⟨member, fun inside => ?_⟩
    rw [whenTrue _ inside] at tagged
    cases tagged
  obtain ⟨firstWeak, firstWeakSame⟩ := weaken_safe onFirst firstProjects firstSafe
  obtain ⟨secondWeak, secondWeakSame⟩ := weaken_safe onSecond secondProjects secondSafe
  refine ⟨Safe.sumCases scrutineeSafe firstWeak secondWeak, QuasiBorel.Hom.ext fun point => ?_⟩
  cases holds : meaningOn condition region conditionSafe point
  · refine (sumCasesOn_right _ _ _ _ scrutineeSafe secondWeak point (whenFalse point holds)).trans
      ((secondWeakSame _).trans ?_)
    refine (congrArg (fun meaning => QuasiBorel.Hom.toFun meaning _) secondSame).trans ?_
    refine (forceOn_apply _ _ iteSafe.ite_second _).trans ?_
    refine Eq.trans ?_ (forceOn_apply _ safe iteSafe point).symm
    exact (iteOn_false condition first second iteSafe conditionSafe iteSafe.ite_second point
      holds).symm
  · refine (sumCasesOn_left _ _ _ _ scrutineeSafe firstWeak point (whenTrue point holds)).trans
      ((firstWeakSame _).trans ?_)
    refine (congrArg (fun meaning => QuasiBorel.Hom.toFun meaning _) firstSame).trans ?_
    refine (forceOn_apply _ _ iteSafe.ite_first _).trans ?_
    refine Eq.trans ?_ (forceOn_apply _ safe iteSafe point).symm
    exact (iteOn_true condition first second iteSafe conditionSafe iteSafe.ite_first point
      holds).symm

/-- A force of a value case refines to the code case on the same scrutinee,
whose branches run what each selected value's force refines to. Both cases
read each branch on the same region. -/
@[trust_claim] theorem force_valueSumCases_lawRefines {context : Ctx} {grade : Grade}
    {result left right : Ty} (scrutinee : Val context (.sum left right))
    (first : Val (left :: context) (.thunk grade result))
    (second : Val (right :: context) (.thunk grade result))
    {onFirst : Code (left :: context) grade result}
    {onSecond : Code (right :: context) grade result}
    (firstRefines : LawRefines (.force first) onFirst)
    (secondRefines : LawRefines (.force second) onSecond) :
    LawRefines (Phrase.force (Phrase.valueSumCases scrutinee first second))
      (Phrase.sumCases scrutinee onFirst onSecond) := by
  intro region safe
  have casesSafe := safe.force_child
  obtain ⟨firstSafe, firstSame⟩ := firstRefines _ (Safe.force casesSafe.valueSumCases_first)
  obtain ⟨secondSafe, secondSame⟩ := secondRefines _ (Safe.force casesSafe.valueSumCases_second)
  refine ⟨Safe.sumCases casesSafe.valueSumCases_scrutinee firstSafe secondSafe,
    QuasiBorel.Hom.ext fun point => ?_⟩
  cases tagged : meaningOn scrutinee region casesSafe.valueSumCases_scrutinee point with
  | inl value =>
      refine (sumCasesOn_left scrutinee onFirst onSecond _ casesSafe.valueSumCases_scrutinee
          firstSafe point tagged).trans
        ?_
      refine (congrArg (fun meaning => QuasiBorel.Hom.toFun meaning _) firstSame).trans ?_
      refine (forceOn_apply _ _ casesSafe.valueSumCases_first _).trans ?_
      refine Eq.trans ?_ (forceOn_apply _ safe casesSafe point).symm
      exact (valueSumCasesOn_left scrutinee first second casesSafe casesSafe.valueSumCases_scrutinee
        casesSafe.valueSumCases_first point tagged).symm
  | inr value =>
      refine (sumCasesOn_right scrutinee onFirst onSecond _ casesSafe.valueSumCases_scrutinee
          secondSafe point tagged).trans
        ?_
      refine (congrArg (fun meaning => QuasiBorel.Hom.toFun meaning _) secondSame).trans ?_
      refine (forceOn_apply _ _ casesSafe.valueSumCases_second _).trans ?_
      refine Eq.trans ?_ (forceOn_apply _ safe casesSafe point).symm
      exact (valueSumCasesOn_right scrutinee first second casesSafe
        casesSafe.valueSumCases_scrutinee casesSafe.valueSumCases_second point tagged).symm

@[trust_claim] theorem force_app_lam_lawRefines {context : Ctx} {argument result : Ty}
    {grade : Grade} (body : Val (argument :: context) (.thunk grade result))
    (value : Val context argument) {rewritten : Code (argument :: context) grade result}
    (refines : LawRefines (.force body) rewritten) :
    LawRefines (.force (.app (.lam body) value)) (.bind (.ret value) rewritten) := by
  intro region safe
  have appSafe := safe.force_child
  have functionSafe := appSafe.app_function
  have bodySafe := functionSafe.lam_body
  have valueSafe := appSafe.app_argument
  obtain ⟨rewrittenSafe, same⟩ := refines (region.extend argument) (Safe.force bodySafe)
  have boundSafe := bind_safe (.ret value) rewritten (Safe.ret valueSafe) rewrittenSafe
  refine ⟨boundSafe, Hom.ext fun point => ?_⟩
  let inner : (region.extend argument).space.Carrier :=
    ⟨(meaningOn value region valueSafe point, point.val), point.property⟩
  refine (bind_ret_on value rewritten boundSafe valueSafe rewrittenSafe
      (fun point => point.property) point).trans
    ?_
  refine (congrArg (fun law => Hom.toFun law inner) same).trans ?_
  refine (forceOn_apply body _ bodySafe inner).trans ?_
  refine (lamOn_apply body functionSafe bodySafe point
      (meaningOn value region valueSafe point)).symm.trans
    ?_
  refine (appOn_apply (.lam body) value appSafe functionSafe valueSafe point).symm.trans ?_
  exact (forceOn_apply _ safe appSafe point).symm

@[trust_claim] theorem lam_lawRefines {context : Ctx} {argument result : Ty}
    {body rewritten : Val (argument :: context) result} (refines : LawRefines body rewritten) :
    LawRefines (.lam body) (.lam rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines (region.extend argument) safe.lam_body
  refine ⟨Safe.lamOn rewrittenSafe, Hom.ext fun point => Hom.ext fun value => ?_⟩
  rw [lamOn_apply rewritten (Safe.lamOn rewrittenSafe) rewrittenSafe point value,
    lamOn_apply body safe safe.lam_body point value, same]

@[trust_claim] theorem app_lawRefines {context : Ctx} {argument result : Ty}
    {function rewrittenFunction : Val context (.arrow argument result)}
    {value rewrittenValue : Val context argument}
    (functions : LawRefines function rewrittenFunction) (values : LawRefines value rewrittenValue) :
    LawRefines (.app function value) (.app rewrittenFunction rewrittenValue) := by
  intro region safe
  obtain ⟨functionSafe, functionSame⟩ := functions region safe.app_function
  obtain ⟨valueSafe, valueSame⟩ := values region safe.app_argument
  refine ⟨Safe.app functionSafe valueSafe, Hom.ext fun point => ?_⟩
  rw [appOn_apply rewrittenFunction rewrittenValue (Safe.app functionSafe valueSafe) functionSafe
      valueSafe point,
    appOn_apply function value safe safe.app_function safe.app_argument point, functionSame,
    valueSame]

/-- Every force refines to `forced`: a thunk literal to its body, a conditional
or a value case to a code case over its branches, and any other force to
itself. Each alternative reads only the caller's region. -/
@[trust_claim] theorem forced_refines {context : Ctx} {grade : Grade} {result : Ty}
    (value : Val context (.thunk grade result)) :
    LawRefines (.force value) (Lower.Thunk.forced value) := by
  refine Lower.Thunk.forced_induction
    (fun value => LawRefines (.force value) (Lower.Thunk.forced value)) ?_ ?_ ?_ ?_ ?_ value.size
    value (Nat.le_refl _)
  · intro context body scope safe
    obtain ⟨same, equal⟩ := force_thunk_safe body scope
    let bodySafe := same.mp safe
    exact ⟨bodySafe, (equal bodySafe).symm⟩
  · intro context condition first second firstIH secondIH
    rw [Lower.Thunk.forced_ite]
    exact force_ite_lawRefines condition first second firstIH secondIH
  · intro context left right scrutinee first second firstIH secondIH
    rw [Lower.Thunk.forced_valueSumCases]
    exact force_valueSumCases_lawRefines scrutinee first second firstIH secondIH
  · intro context argument body value bodyIH
    rw [Lower.Thunk.forced_app_lam]
    exact force_app_lam_lawRefines body value bodyIH
  · intro context value other
    rw [Lower.Thunk.forced_of_selects value other]
    exact LawRefines.refl _

set_option linter.unnecessarySimpa false in
/-- A flat phrase is safe on every region: plain syntax, with forces read as
the safety rules read them. -/
@[trust_claim] theorem safe_of_flat {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (known : Lower.Thunk.Known context) forces,
      Lower.Thunk.Flat phrase known forces = true →
        ∀ scope : Region context, Safe phrase scope := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro known forces flatPhrase scope
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      exact bind_safe source body (sourceIH known forces flatPhrase.1 scope)
        (bodyIH _ forces flatPhrase.2 _)
  | sumCases scrutinee first second _ firstIH secondIH =>
      intro known forces flatPhrase scope
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      have firstSafe := safe_of_plain scrutinee forces flatPhrase.1 Measure.Set.univ
      have secondSafe := firstIH _ forces flatPhrase.2.1 Measure.Set.univ
      have thirdSafe := secondIH _ forces flatPhrase.2.2 Measure.Set.univ
      safe
  | vmap values body _ bodyIH =>
      intro known forces flatPhrase scope
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      have valuesSafe := safe_of_plain values forces flatPhrase.1 Measure.Set.univ
      have bodySafe := bodyIH _ forces flatPhrase.2 Measure.Set.univ
      safe
  | ret value valueIH =>
      intro known forces flatPhrase scope
      simp only [Lower.Thunk.Flat] at flatPhrase
      have childSafe := valueIH known forces flatPhrase Measure.Set.univ
      safe
  | thunk body bodyIH =>
      intro known forces flatPhrase scope
      simp only [Lower.Thunk.Flat] at flatPhrase
      exact Safe.thunk (bodyIH known false flatPhrase scope)
  | force value valueIH =>
      intro known forces flatPhrase scope
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      exact Safe.force (valueIH known forces flatPhrase.1 scope)
  | _ =>
      intro known forces flatPhrase scope
      exact safe_of_plain _ forces
        (by simpa only [Lower.Thunk.Flat, Lower.Thunk.plain, Bool.false_eq_true] using flatPhrase)
        scope

/-- A returned value refines as the value does. -/
@[trust_claim] theorem ret_lawRefines {context : Ctx} {ty : Ty} {value rewritten : Val context ty}
    (refines : LawRefines value rewritten) :
    LawRefines (Phrase.ret value) (Phrase.ret rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.ret_value
  exact ⟨Safe.ret rewrittenSafe,
    (ret_eq _ _).trans
      ((congrArg (QuasiBorel.Hom.comp (Laws.unit .prob _)) same).trans (ret_eq _ _).symm)⟩

/-- A thunk refines as its code does: on a region, a thunk is safe where its
code is, and reads its code's meaning there. -/
@[trust_claim] theorem thunk_lawRefines {context : Ctx} {grade : Grade} {result : Ty}
    {body rewritten : Code context grade result} (refines : LawRefines body rewritten) :
    LawRefines (Phrase.thunk body) (Phrase.thunk rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.thunk_body
  exact ⟨Safe.thunk rewrittenSafe,
    QuasiBorel.Hom.ext fun point =>
      (thunkOn_apply _ _ rewrittenSafe point).trans
        ((congrArg (fun meaning => QuasiBorel.Hom.toFun meaning point) same).trans
          (thunkOn_apply _ safe safe.thunk_body point).symm)⟩

/-- A force refines as the forced value does. -/
@[trust_claim] theorem force_lawRefines {context : Ctx} {grade : Grade} {result : Ty}
    {value rewritten : Val context (.thunk grade result)} (refines : LawRefines value rewritten) :
    LawRefines (Phrase.force value) (Phrase.force rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.force_child
  exact ⟨Safe.force rewrittenSafe,
    QuasiBorel.Hom.ext fun point =>
      (forceOn_apply _ _ rewrittenSafe point).trans
        ((congrArg (fun meaning => QuasiBorel.Hom.toFun meaning point) same).trans
          (forceOn_apply _ safe safe.force_child point).symm)⟩

/-- Inlining a flat phrase refines its substitution at arbitrary judgment,
context and caller region. Values and arguments remain the same substitution;
known thunk binds and forces use the core's regional equations, and a thunk's
code is inlined under the thunk. -/
@[trust_claim] theorem inline_refines {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ (known : Lower.Thunk.Known source) forces,
      Lower.Thunk.Flat phrase known forces = true →
        ∀ {target : Ctx} (substitution : Substitution source target),
          LawRefines (phrase.subst substitution) (Lower.Thunk.inline phrase substitution) := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro known forces flatPhrase target substitution
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      by_cases notThunk : Lower.Thunk.returnsThunk source = false
      · rw [Lower.Thunk.inline_bind _ _ _ notThunk]
        exact (bind_source_lawRefines _ (sourceIH known forces flatPhrase.1 substitution)).trans
          (bind_congr_lawRefines _ (bodyIH _ forces flatPhrase.2 substitution.lift))
      · obtain ⟨grade, ty, rfl, code, rfl, same⟩ :=
          Lower.Thunk.returned_of_returnsThunk (Bool.not_eq_false _ ▸ notThunk)
        cases eq_of_heq same
        rw [Lower.Thunk.inline_returned]
        have built := bind_source_lawRefines (body.subst substitution.lift)
          (sourceIH known forces flatPhrase.1 substitution)
        have beta := ret_bind_lawRefines
          (LawRefines.refl (.thunk (Lower.Thunk.inline code substitution)))
          (body.subst substitution.lift)
        rw [Lower.Thunk.instantiate_lift] at beta
        exact built.trans (beta.trans (bodyIH _ forces flatPhrase.2
          (Substitution.push substitution (.thunk (Lower.Thunk.inline code substitution)))))
  | sumCases scrutinee first second _ firstIH secondIH =>
      intro known forces flatPhrase target substitution
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      exact sumCases_congr_lawRefines _ (firstIH _ forces flatPhrase.2.1 substitution.lift)
        (secondIH _ forces flatPhrase.2.2 substitution.lift)
  | vmap values body _ bodyIH =>
      intro known forces flatPhrase target substitution
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      exact vmap_congr_lawRefines _ (bodyIH _ forces flatPhrase.2 substitution.lift)
  | ret value valueIH =>
      intro known forces flatPhrase target substitution
      simp only [Lower.Thunk.Flat] at flatPhrase
      rw [Lower.Thunk.inline_ret]
      exact ret_lawRefines (valueIH known forces flatPhrase substitution)
  | thunk body bodyIH =>
      intro known forces flatPhrase target substitution
      simp only [Lower.Thunk.Flat] at flatPhrase
      rw [Lower.Thunk.inline_thunk]
      exact thunk_lawRefines (bodyIH known false flatPhrase substitution)
  | lam body bodyIH =>
      intro known forces flatPhrase target substitution
      rw [Lower.Thunk.inline_lam]
      exact lam_lawRefines
        (bodyIH known.lift forces (Lower.Thunk.flat_of_plain _ _ _ flatPhrase) substitution.lift)
  | app function argument functionIH argumentIH =>
      intro known forces flatPhrase target substitution
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      rw [Lower.Thunk.inline_app]
      exact app_lawRefines
        (functionIH known forces (Lower.Thunk.flat_of_plain _ _ _ flatPhrase.1) substitution)
        (argumentIH known forces (Lower.Thunk.flat_of_plain _ _ _ flatPhrase.2) substitution)
  | force value valueIH =>
      intro known forces flatPhrase target substitution
      simp only [Lower.Thunk.Flat, Bool.and_eq_true] at flatPhrase
      rw [Lower.Thunk.inline_force]
      exact (force_lawRefines (valueIH known forces flatPhrase.1 substitution)).trans
        (forced_refines _)
  | lift body _ =>
      intro known forces flatPhrase
      simp only [Lower.Thunk.Flat] at flatPhrase
      cases flatPhrase
  | promote body _ =>
      intro known forces flatPhrase
      simp only [Lower.Thunk.Flat] at flatPhrase
      cases flatPhrase
  | fix initial body _ _ =>
      intro known forces flatPhrase
      simp only [Lower.Thunk.Flat] at flatPhrase
      cases flatPhrase
  | rankFix _ _ _ _ _ _ _ =>
      intro known forces flatPhrase
      simp only [Lower.Thunk.Flat] at flatPhrase
      cases flatPhrase
  | _ =>
      intro known forces _ target substitution
      exact LawRefines.refl _

/-- The inlined phrase is safe wherever its substituted original is safe. -/
@[trust_claim] theorem inline_safe {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (known : Lower.Thunk.Known source) (forces : Bool)
    (flatPhrase : Lower.Thunk.Flat phrase known forces = true)
    (substitution : Substitution source target) (scope : Region target)
    (safe : Safe (phrase.subst substitution) scope) :
    Safe (Lower.Thunk.inline phrase substitution) scope :=
  (inline_refines phrase known forces flatPhrase substitution scope safe).choose

/-- Independent readings of the original and the inlining agree on the same
caller region, including higher-order values and arguments. -/
@[trust_claim] theorem meaningOn_inline {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (known : Lower.Thunk.Known source) (forces : Bool)
    (flatPhrase : Lower.Thunk.Flat phrase known forces = true)
    (substitution : Substitution source target) (scope : Region target)
    (safe : Safe (phrase.subst substitution) scope)
    (inlined : Safe (Lower.Thunk.inline phrase substitution) scope) :
    meaningOn (Lower.Thunk.inline phrase substitution) scope inlined =
      meaningOn (phrase.subst substitution) scope safe := by
  obtain ⟨derived, equal⟩ := inline_refines phrase known forces flatPhrase substitution scope safe
  exact equal

/-- Substitution images remain safe everywhere beneath one more binder. -/
theorem images_lift {source target : Ctx} {bound : Ty} {substitution : Substitution source target}
    (images : ∀ {ty : Ty} (boundVar : Var source ty),
      Safe (substitution boundVar) Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      Safe (substitution.lift boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail boundVar =>
      Safe.rename (substitution boundVar) (Renaming.weaken bound) (images boundVar)

/-- A lifted substitution reads a new binder as itself and agrees on its tail. -/
theorem lifted_meaning_agreement {source target : Ctx} {bound : Ty}
    (substitution : Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Safe (substitution boundVar) Measure.Set.univ)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      meaning (substitution boundVar) (images boundVar) input = lookup boundVar original)
    (argument : (Space.Types.space bound).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      meaning (substitution.lift boundVar) (images_lift images boundVar) (argument, input) =
        lookup boundVar (argument, original)
  | _, .head => Values.var_apply .head _ (argument, input)
  | _, .tail boundVar =>
      (Meaning.weaken (bound := bound) (substitution boundVar) (images boundVar)
          (images_lift (bound := bound) images (.tail boundVar)) argument input).trans
        (agreement boundVar)

/-- Inlining a flat phrase agrees with its original at environments related
by the substituted values, with independent safe readings on both sides. -/
@[trust_claim] theorem meaning_inline_at {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (known : Lower.Thunk.Known source) (forces : Bool)
    (flatPhrase : Lower.Thunk.Flat phrase known forces = true) (safe : Safe phrase Measure.Set.univ)
    {target : Ctx} (substitution : Substitution source target)
    (images : ∀ {ty : Ty} (boundVar : Var source ty), Safe (substitution boundVar) Measure.Set.univ)
    (inlined : Safe (Lower.Thunk.inline phrase substitution) Measure.Set.univ)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      meaning (substitution boundVar) (images boundVar) input = lookup boundVar original) :
    meaning (Lower.Thunk.inline phrase substitution) inlined input =
      meaning phrase safe original := by
  let substituted := subst phrase substitution images safe
  exact (meaning_apply _ inlined input).trans
    ((congrArg (fun reading => reading ⟨input, trivial⟩)
        (meaningOn_inline phrase known forces flatPhrase substitution Measure.Set.univ substituted
          inlined)).trans
      ((meaning_apply _ substituted input).symm.trans
        (subst_at phrase safe substitution images substituted input original agreement)))

end RePPL.Choir.Law.Thunk.Inline
