module

public import RePPL.Ch.Cps.Compile
public import RePPL.Ch.Cps.Law
public import RePPL.Ch.Meaning.Rewrite
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # A `fix` refines to its stack loop

`promote_lawRefines` is the rewrite of a promoted `fix` whose body compiles,
under any acceptance: given its site bodies safe everywhere, the promoted `fix`
refines to its stack loop on every region where it is safe
(`fix_translates_lawRefines` under promotion). It needs no termination premise beyond the
source's own safety on the region, so a pass may apply it wherever it meets a
promoted `fix`, under whatever it holds.

`promoted?` is the rewrite a pass runs: the loop, when the body compiles and
the same acceptance takes every site body, which gives their safety
(`promoted?_lawRefines`). It is a computation, so a proof checks an answer by
evaluation. `rewritePromoted` is that loop, or the promoted `fix` itself when
there is none, so its law holds unconditionally
(`rewritePromoted_lawRefines`).
-/

namespace RePPL.Ch.Cps

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Cps.Translate (loop again)
open RePPL.Ch.Cps.Compile (compile Compiled paths mem_paths)

theorem fix_translates_lawRefines {state result : Ty} {layout : Defun.Records.Layout}
    {context : Ctx} (init : Val context state)
    {body : Code (state :: again state result :: context) .sfin result}
    {entry : Code (state :: Translate.stack layout :: context) .sfin
      (Translate.outcome state result layout)}
    {bodies : Translate.Bodies state result layout context}
    (translates : Translate.Translates bodies Translate.Scope.root body entry)
    (bodiesSafe : ∀ path, Safe (bodies path) Measure.Set.univ)
    {init' : Val context (Translate.machine state result layout)}
    {step' : Code (Translate.machine state result layout :: context) .sfin
      (Translate.outcome state result layout)}
    (initEq : Phrase.pair (Phrase.inl init) Phrase.listNil = init')
    (stepEq : Translate.step entry bodies = step') :
    Rewrite.LawRefines (.fix init body) (Code.stateFix init' step') := by
  rw [← initEq, ← stepEq]
  intro region safe
  have loopSafe := Law.stateFix_safe_on translates bodiesSafe init (Safe.fix_init safe)
  exact ⟨loopSafe, QuasiBorel.Hom.ext fun point =>
    (Law.fix_eq_loop_on translates bodiesSafe init safe loopSafe point).symm⟩

theorem promote_translates_lawRefines {state result : Ty} {layout : Defun.Records.Layout}
    {context : Ctx} (init : Val context state)
    {body : Code (state :: again state result :: context) .sfin result}
    {entry : Code (state :: Translate.stack layout :: context) .sfin
      (Translate.outcome state result layout)}
    {bodies : Translate.Bodies state result layout context}
    (translates : Translate.Translates bodies Translate.Scope.root body entry)
    (bodiesSafe : ∀ path, Safe (bodies path) Measure.Set.univ) :
    Rewrite.LawRefines (.promote (.fix init body)) (loop init entry bodies) :=
  Rewrite.promote_congr_lawRefines (fix_translates_lawRefines init translates bodiesSafe rfl rfl)

/-- A promoted `fix` whose body compiles refines to its stack loop, given its
site bodies safe everywhere. -/
theorem promote_lawRefines {accept : Accept} {state result : Ty} {context : Ctx}
    {init : Val context state} {body : Code (state :: again state result :: context) .sfin result}
    {compiled : Compiled state result context} (found : compile accept body = some compiled)
    (bodiesSafe : ∀ path, Safe (compiled.bodies path) Measure.Set.univ) :
    Rewrite.LawRefines (.promote (.fix init body)) (loop init compiled.entry compiled.bodies) :=
  promote_translates_lawRefines init (Compile.compile_translates found) bodiesSafe

/-- The stack loop of a promoted `fix`, when its body compiles under `accept`
and `accept` takes every site body. -/
def promoted? (accept : Accept) {state result : Ty} {context : Ctx} (init : Val context state)
    (body : Code (state :: again state result :: context) .sfin result) :
    Option (Code context .prob result) :=
  match compile accept body with
  | some compiled =>
      if (paths compiled.layout).all fun path => accept.code (compiled.bodies path) then
        some (loop init compiled.entry compiled.bodies)
      else none
  | none => none

theorem promoted?_lawRefines {accept : Accept} {state result : Ty} {context : Ctx}
    {init : Val context state} {body : Code (state :: again state result :: context) .sfin result}
    {target : Code context .prob result} (found : promoted? accept init body = some target) :
    Rewrite.LawRefines (.promote (.fix init body)) target := by
  unfold promoted? at found
  split at found
  next compiled compiledEq =>
    split at found
    next accepted =>
      cases found
      exact promote_lawRefines compiledEq fun path =>
        accept.code_safe _ (List.all_eq_true.mp accepted path (mem_paths path))
    next => cases found
  next => cases found

/-- A promoted `fix` as its stack loop when `promoted?` finds one, and as
itself otherwise. -/
def rewritePromoted (accept : Accept) {state result : Ty} {context : Ctx}
    (init : Val context state) (body : Code (state :: again state result :: context) .sfin result) :
    Code context .prob result :=
  (promoted? accept init body).getD (.promote (.fix init body))

theorem rewritePromoted_lawRefines (accept : Accept) {state result : Ty} {context : Ctx}
    (init : Val context state) (body : Code (state :: again state result :: context) .sfin result) :
    Rewrite.LawRefines (.promote (.fix init body)) (rewritePromoted accept init body) := by
  unfold rewritePromoted
  cases found : promoted? accept init body with
  | some target => exact promoted?_lawRefines found
  | none => exact Rewrite.LawRefines.refl _

def bodiesLeaf {state result : Ty} (layout : Defun.Records.Layout) {context captures : Ctx}
    (site : Code (Translate.siteContext state result layout captures context) .sfin
      (Translate.outcome state result layout)) :
    (path : Defun.Records.Layout.Path (.leaf captures)) →
      Code (Translate.siteContext state result layout path.captures context) .sfin
        (Translate.outcome state result layout)
  | .here => site

def bodiesNode {state result : Ty} (layout : Defun.Records.Layout)
    {left right : Defun.Records.Layout} {context : Ctx}
    (onLeft : (path : Defun.Records.Layout.Path left) →
      Code (Translate.siteContext state result layout path.captures context) .sfin
        (Translate.outcome state result layout))
    (onRight : (path : Defun.Records.Layout.Path right) →
      Code (Translate.siteContext state result layout path.captures context) .sfin
        (Translate.outcome state result layout)) :
    (path : Defun.Records.Layout.Path (.node left right)) →
      Code (Translate.siteContext state result layout path.captures context) .sfin
        (Translate.outcome state result layout)
  | .left path => onLeft path
  | .right path => onRight path

theorem bodiesLeaf_safe {state result : Ty} (layout : Defun.Records.Layout)
    {context captures : Ctx}
    (site : Code (Translate.siteContext state result layout captures context) .sfin
      (Translate.outcome state result layout))
    (safe : Safe site Measure.Set.univ) :
    ∀ path, Safe (bodiesLeaf layout site path) Measure.Set.univ
  | .here => safe

theorem bodiesNode_safe {state result : Ty} (layout : Defun.Records.Layout)
    {left right : Defun.Records.Layout} {context : Ctx}
    {onLeft : (path : Defun.Records.Layout.Path left) →
      Code (Translate.siteContext state result layout path.captures context) .sfin
        (Translate.outcome state result layout)}
    {onRight : (path : Defun.Records.Layout.Path right) →
      Code (Translate.siteContext state result layout path.captures context) .sfin
        (Translate.outcome state result layout)}
    (leftSafe : ∀ path, Safe (onLeft path) Measure.Set.univ)
    (rightSafe : ∀ path, Safe (onRight path) Measure.Set.univ) :
    ∀ path, Safe (bodiesNode layout onLeft onRight path) Measure.Set.univ
  | .left path => leftSafe path
  | .right path => rightSafe path

theorem calls_var {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (scope : Translate.Scope state result layout context local_ source target) :
    scope.Calls (.var scope.againVar) := by
  intro _ drop dropped
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, dropped]
  rfl

theorem calls_app_left {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    {scope : Translate.Scope state result layout context local_ source target}
    {argTy resTy : Ty} {fn : Val source (.arrow argTy resTy)} (arg : Val source argTy)
    (calls : scope.Calls fn) : scope.Calls (.app fn arg) := by
  intro _ drop dropped
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, calls drop dropped]
  rfl

theorem calls_force {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    {scope : Translate.Scope state result layout context local_ source target}
    {grade : Grade} {ty : Ty} {thunk : Val source (.thunk grade ty)}
    (calls : scope.Calls thunk) : scope.Calls (.force thunk) := by
  intro _ drop dropped
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, calls drop dropped]
  rfl

theorem calls_lift {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    {scope : Translate.Scope state result layout context local_ source target}
    {ty : Ty} {inner : Code source .prob ty}
    (calls : scope.Calls inner) : scope.Calls (.lift inner) := by
  intro _ drop dropped
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, calls drop dropped]
  rfl

theorem calls_bind_left {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    {scope : Translate.Scope state result layout context local_ source target}
    {first second : Ty} {left right : Grade} {start : Code source left first}
    (rest : Code (first :: source) right second)
    (calls : scope.Calls start) : scope.Calls (.bind start rest) := by
  intro _ drop dropped
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, calls drop dropped]
  rfl

theorem calls_bind_right {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    {scope : Translate.Scope state result layout context local_ source target}
    {first second : Ty} {left right : Grade} (start : Code source left first)
    {rest : Code (first :: source) right second}
    (calls : (scope.cons first).Calls rest) : scope.Calls (.bind start rest) := by
  intro _ drop dropped
  have lifted : drop.lift (scope.cons first).againVar = none := by
    change Var.tail <$> drop scope.againVar = none
    rw [dropped]
    rfl
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, calls drop.lift lifted]
  cases Syntax.Binding.PartialRenaming.renameOption start drop <;> rfl

theorem calls_sumCases_left {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    {scope : Translate.Scope state result layout context local_ source target}
    {left right ty : Ty} {grade : Grade} (scrutinee : Val source (.sum left right))
    {first : Code (left :: source) grade ty} (second : Code (right :: source) grade ty)
    (calls : (scope.cons left).Calls first) : scope.Calls (.sumCases scrutinee first second) := by
  intro _ drop dropped
  have lifted : drop.lift (scope.cons left).againVar = none := by
    change Var.tail <$> drop scope.againVar = none
    rw [dropped]
    rfl
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, calls drop.lift lifted]
  cases Syntax.Binding.PartialRenaming.renameOption scrutinee drop <;> rfl

theorem calls_sumCases_right {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    {scope : Translate.Scope state result layout context local_ source target}
    {left right ty : Ty} {grade : Grade} (scrutinee : Val source (.sum left right))
    (first : Code (left :: source) grade ty) {second : Code (right :: source) grade ty}
    (calls : (scope.cons right).Calls second) : scope.Calls (.sumCases scrutinee first second) := by
  intro _ drop dropped
  have lifted : drop.lift (scope.cons right).againVar = none := by
    change Var.tail <$> drop scope.againVar = none
    rw [dropped]
    rfl
  simp only [Syntax.Binding.PartialRenaming.renameOption_step, calls drop.lift lifted]
  cases Syntax.Binding.PartialRenaming.renameOption scrutinee drop <;>
    cases Syntax.Binding.PartialRenaming.renameOption first drop.lift <;> rfl

theorem answerEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    (code : Code local_ .sfin result) (safe : Safe code Measure.Set.univ)
    {src : Code source .sfin result}
    {tgt : Code target .sfin (Translate.outcome state result layout)}
    (srcEq : code.rename scope.sourceMap = src)
    (tgtEq : Compile.answerStep scope code = tgt) :
    Translate.Translates bodies scope src tgt := by
  subst srcEq tgtEq
  exact Translate.Translates.answer code safe

theorem tailEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    (argument : Val local_ state) (safe : Safe argument Measure.Set.univ)
    {src : Code source .sfin result}
    {tgt : Code target .sfin (Translate.outcome state result layout)}
    (srcEq : Phrase.force (.app (.var scope.againVar) (argument.rename scope.sourceMap)) = src)
    (tgtEq : Compile.tailStep scope argument = tgt) :
    Translate.Translates bodies scope src tgt := by
  subst srcEq tgtEq
  exact Translate.Translates.tail argument safe

private theorem cast_site_eq {α : Type} {P : α → Type} {a b : α} (h : a = b)
    {x : P a} {y y' : P b} (same : y' = y) (heq : HEq x y) : x = h.symm ▸ y' := by
  cases h
  cases same
  exact eq_of_heq heq

theorem pushEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    (argument : Val local_ state) (safe : Safe argument Measure.Set.univ)
    (path : Defun.Records.Layout.Path layout) (captured : path.captures = scope.captures)
    {rest : Code (result :: source) .sfin result}
    {restStep : Code (result :: target) .sfin (Translate.outcome state result layout)}
    {site : Code (Translate.siteContext state result layout scope.captures context) .sfin
      (Translate.outcome state result layout)}
    {src : Code source .sfin result}
    {tgt : Code target .sfin (Translate.outcome state result layout)}
    (restTranslates : Translate.Translates bodies (scope.cons result) rest restStep)
    (siteEq : restStep.subst (Syntax.Binding.Substitution.lift scope.restore) = site)
    (lookupEq : HEq (bodies path) site)
    (srcEq : Phrase.bind (.force (.app (.var scope.againVar) (argument.rename scope.sourceMap))) rest = src)
    (tgtEq : Compile.pushStep scope argument path captured = tgt) :
    Translate.Translates bodies scope src tgt := by
  subst srcEq tgtEq
  exact Translate.Translates.push argument safe path captured restTranslates
    (cast_site_eq (P := fun c =>
      Code (Translate.siteContext state result layout c context) .sfin
        (Translate.outcome state result layout)) captured siteEq lookupEq)

theorem joinEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    (path : Defun.Records.Layout.Path layout) (captured : path.captures = scope.captures)
    {start : Code source .sfin result} (calls : scope.Calls start)
    {startStep : Code (Translate.stack layout :: target) .sfin (Translate.outcome state result layout)}
    {rest : Code (result :: source) .sfin result}
    {restStep : Code (result :: target) .sfin (Translate.outcome state result layout)}
    {site : Code (Translate.siteContext state result layout scope.captures context) .sfin
      (Translate.outcome state result layout)}
    {tgt : Code target .sfin (Translate.outcome state result layout)}
    (startTranslates : Translate.Translates bodies scope.over start startStep)
    (restTranslates : Translate.Translates bodies (scope.cons result) rest restStep)
    (siteEq : restStep.subst (Syntax.Binding.Substitution.lift scope.restore) = site)
    (lookupEq : HEq (bodies path) site)
    (tgtEq : Compile.joinStep scope path captured startStep = tgt) :
    Translate.Translates bodies scope (.bind start rest) tgt := by
  subst tgtEq
  exact Translate.Translates.join path captured calls startTranslates restTranslates
    (cast_site_eq (P := fun c =>
      Code (Translate.siteContext state result layout c context) .sfin
        (Translate.outcome state result layout)) captured siteEq lookupEq)

theorem bindProbEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    {first : Ty} (code : Code local_ .prob first) (safe : Safe code Measure.Set.univ)
    {rest : Code (first :: source) .sfin result}
    {restStep : Code (first :: target) .sfin (Translate.outcome state result layout)}
    {startSrc : Code source .prob first} {codeTgt : Code target .prob first}
    (restTranslates : Translate.Translates bodies (scope.cons first) rest restStep)
    (srcEq : code.rename scope.sourceMap = startSrc)
    (tgtEq : code.rename scope.targetMap = codeTgt) :
    Translate.Translates bodies scope (.bind startSrc rest) (.bind codeTgt restStep) := by
  subst srcEq tgtEq
  exact Translate.Translates.bindProb code safe restTranslates

theorem bindSfinEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    {first : Ty} (code : Code local_ .sfin first) (safe : Safe code Measure.Set.univ)
    {rest : Code (first :: source) .sfin result}
    {restStep : Code (first :: target) .sfin (Translate.outcome state result layout)}
    {startSrc : Code source .sfin first} {codeTgt : Code target .sfin first}
    (restTranslates : Translate.Translates bodies (scope.cons first) rest restStep)
    (srcEq : code.rename scope.sourceMap = startSrc)
    (tgtEq : code.rename scope.targetMap = codeTgt) :
    Translate.Translates bodies scope (.bind startSrc rest) (.bind codeTgt restStep) := by
  subst srcEq tgtEq
  exact Translate.Translates.bindSfin code safe restTranslates

theorem narrowEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    (kept : Ctx) (keep : Syntax.Binding.Renaming kept local_)
    {phrase : Code source .sfin result}
    {step : Code (kept ++ Translate.stack layout :: context) .sfin
      (Translate.outcome state result layout)}
    {tgt : Code target .sfin (Translate.outcome state result layout)}
    (inner : Translate.Translates bodies (scope.narrow kept keep) phrase step)
    (tgtEq : step.rename (scope.embed kept keep) = tgt) :
    Translate.Translates bodies scope phrase tgt := by
  subst tgtEq
  exact Translate.Translates.narrow kept keep inner

theorem casesEq {state result : Ty} {layout : Defun.Records.Layout}
    {context local_ source target : Ctx}
    (bodies : Translate.Bodies state result layout context)
    (scope : Translate.Scope state result layout context local_ source target)
    {left right : Ty} (scrutinee : Val local_ (.sum left right))
    (safe : Safe scrutinee Measure.Set.univ)
    {first : Code (left :: source) .sfin result} {second : Code (right :: source) .sfin result}
    {firstStep : Code (left :: target) .sfin (Translate.outcome state result layout)}
    {secondStep : Code (right :: target) .sfin (Translate.outcome state result layout)}
    {scrutSrc : Val source (.sum left right)} {scrutTgt : Val target (.sum left right)}
    (firstTranslates : Translate.Translates bodies (scope.cons left) first firstStep)
    (secondTranslates : Translate.Translates bodies (scope.cons right) second secondStep)
    (srcEq : scrutinee.rename scope.sourceMap = scrutSrc)
    (tgtEq : scrutinee.rename scope.targetMap = scrutTgt) :
    Translate.Translates bodies scope (.sumCases scrutSrc first second)
      (.sumCases scrutTgt firstStep secondStep) := by
  subst srcEq tgtEq
  exact Translate.Translates.cases scrutinee safe firstTranslates secondTranslates

end RePPL.Ch.Cps
