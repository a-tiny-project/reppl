module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fix.Congr
public import RePPL.Ch.Meaning.Fix.StateLoop
public import RePPL.Ch.Meaning.Rewrite.Global
meta import Trust.Claim

@[expose] public section

/-!
# A tail `fix` is a state loop

A `fix` body is tail when each call of `again` is a whole branch or the last
bind's continuation: `Fix.Congr.Readable`'s four cases, with sources and
scrutinees that never name `again`. `tailStep` reads such a body as a step
that never names `again`:
- a call `force (again s)` steps to `lift (ret (inl s))`;
- an again-free child `c` of the `sfin` grade steps to `bind c (ret (inr x))`;
- a bind keeps its source and steps in its continuation, and a case split
  keeps its scrutinee and steps in its branches.

It is partial: a source or scrutinee that names `again`, a continuation of the
probability grade, or an again-free child of the probability grade where the
body is `sfin` has no step.

Bound into the loop's continuation (`tailAt`, which is `Code.stateTail` at the
body's own scope), a step rewrites to the child it reads (`tailStep_sound`):
by the laws of a lifted source, a returned value, sequencing, and a case split
on an injection or bound into a continuation. Both bodies read, so the step's
state loop rewrites to the tail `fix` (`stateFix_lawRefines`), and promoted
(`stateLoop_lawRefines`). A state-loop certificate on the step, such as a
drift potential, is then one for the `fix`, at the body's own state.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Tail

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Syntax.Binding (PartialRenaming Renaming)
open RePPL.Ch.Syntax.Binding.PartialRenaming (renameOption rename_of_renameOption)
open RePPL.Ch.Meaning.Rewrite (LawRefines)
open RePPL.Ch.Meaning.Fix.Congr (Opened Readable)

variable {state result : Ty} {context : Ctx}

/-- The loop's continuation beneath a `fix` body's binders: a left state calls
`again` there, and a right result is the answer. -/
def tailAt {current : Ctx} (again : Var current (.arrow state (.thunk .sfin result))) :
    Code (.sum state result :: current) .sfin result :=
  let resume : Val current (.arrow state (.thunk .sfin result)) := .var again
  ch% outcome ⊢
    match outcome with
    | inl next => force (resume next)
    | inr done => lift (pure done)

/-- Beneath one more binder, the loop's continuation calls `again` there. -/
theorem tailAt_rename {current : Ctx} (again : Var current (.arrow state (.thunk .sfin result)))
    (bound : Ty) :
    (tailAt again).rename (Renaming.lift (Renaming.weaken bound)) = tailAt (.tail again) :=
  rfl

/-- The loop's continuation at an outcome: a case split of the call and the
return. -/
theorem tailAt_instantiate {current : Ctx}
    (again : Var current (.arrow state (.thunk .sfin result))) (outcome : Val current (.sum state result)) :
    (tailAt again).instantiate outcome =
      .sumCases outcome (.force (.app (.var (.tail again)) (.var .head))) (.lift (.ret (.var .head))) :=
  rfl

/-- The call branch at a state is the call. -/
theorem call_instantiate {current : Ctx} (again : Var current (.arrow state (.thunk .sfin result)))
    (argument : Val current state) :
    (Phrase.force (Phrase.app (Phrase.var (Var.tail again)) (Phrase.var Var.head))).instantiate
        argument =
      Phrase.force (Phrase.app (Phrase.var again) argument) :=
  rfl

/-- The return branch at a value returns it. -/
theorem return_instantiate {current : Ctx} {ty : Ty} (value : Val current ty) :
    (Phrase.lift (Phrase.ret (Phrase.var (Var.head : Var (ty :: current) ty)))).instantiate value =
      Phrase.lift (Phrase.ret value) :=
  rfl

section Step

/-- An again-free child of the `sfin` grade as a step: its value, returned on
the right. -/
def finish {erased : Ctx} {ty : Ty} :
    {grade : Grade} → Code erased grade ty → Option (Code erased .sfin (.sum state ty))
  | .sfin, child => some (.bind child (.ret (.inr (.var .head))))
  | .prob, _ => none

/-- A child's step when it strengthens past `again`, and `otherwise` when it
does not. -/
def ownOr {current erased : Ctx} (drop : PartialRenaming current erased) {grade : Grade} {ty : Ty}
    (code : Code current grade ty) (otherwise : Option (Code erased .sfin (.sum state ty))) :
    Option (Code erased .sfin (.sum state ty)) :=
  match renameOption code drop with
  | some dropped => finish dropped
  | none => otherwise

/-- A call of `again` at a state that strengthens steps to that state, on the
left. -/
def callOf {current erased : Ctx} (drop : PartialRenaming current erased)
    (again : Var current (.arrow state (.thunk .sfin result))) {argumentTy : Ty} {grade : Grade}
    {ty : Ty} (boundVar : Var current (.arrow argumentTy (.thunk grade ty)))
    (argument : Val current argumentTy) : Option (Code erased .sfin (.sum state ty)) :=
  if same : Ty.arrow argumentTy (.thunk grade ty) = .arrow state (.thunk .sfin result) then
    if (same ▸ boundVar : Var current (.arrow state (.thunk .sfin result))) = again then
      (renameOption ((Ty.arrow.inj same).1 ▸ argument : Val current state) drop).map
        fun dropped => .lift (.ret (.inl dropped))
    else none
  else none

/-- A function applied to a value, when it is a call of `again`. -/
def callFunction {current erased : Ctx} (drop : PartialRenaming current erased)
    (again : Var current (.arrow state (.thunk .sfin result))) {argumentTy : Ty} {grade : Grade}
    {ty : Ty} :
    Val current (.arrow argumentTy (.thunk grade ty)) → Val current argumentTy →
      Option (Code erased .sfin (.sum state ty))
  | .var boundVar, argument => callOf drop again boundVar argument
  | _, _ => none

/-- A forced thunk, when it is a call of `again`. -/
def callThunk {current erased : Ctx} (drop : PartialRenaming current erased)
    (again : Var current (.arrow state (.thunk .sfin result))) {grade : Grade} {ty : Ty} :
    Val current (.thunk grade ty) → Option (Code erased .sfin (.sum state ty))
  | .app function argument => callFunction drop again function argument
  | _ => none

/-- A bind of a strengthened source into a stepped continuation of the `sfin`
grade. -/
def joined {erased : Ctx} {first ty : Ty} :
    (left right : Grade) → Option (Code erased left first) →
      Option (Code (first :: erased) .sfin (.sum state ty)) →
        Option (Code erased .sfin (.sum state ty))
  | .prob, .sfin, some source, some body => some (.bind source body)
  | .sfin, .sfin, some source, some body => some (.bind source body)
  | _, _, _, _ => none

/-- What a phrase steps to: code steps to `sfin` code of the next state or the
code's value. Values and argument lists have no step. -/
abbrev Stepped (state : Ty) (erased : Ctx) : Judgment → Type
  | .code _ ty => Code erased .sfin (.sum state ty)
  | .val _ => PUnit
  | .args _ => PUnit

/-- Code's step when it strengthens past `again`, and `otherwise` when it does
not. -/
def ownAt {current erased : Ctx} (drop : PartialRenaming current erased) :
    {judgment : Judgment} → Phrase current judgment → Option (Stepped state erased judgment) →
      Option (Stepped state erased judgment)
  | .code _ _, code, otherwise => ownOr drop code otherwise
  | .val _, _, _ => none
  | .args _, _, _ => none

/-- A phrase's step, at the partial renaming that erases `again` and at `again`
itself, at every judgment, so that it recurses on the phrase. -/
def tailStepAt : {current erased : Ctx} → PartialRenaming current erased →
    Var current (.arrow state (.thunk .sfin result)) → {judgment : Judgment} →
      Phrase current judgment → Option (Stepped state erased judgment)
  | _, _, drop, again, _, phrase =>
      ownAt drop phrase
        (match phrase with
          | .force thunk => callThunk drop again thunk
          | @Phrase.bind _ _ _ left right source body =>
              joined left right (renameOption source drop)
                (tailStepAt (PartialRenaming.lift drop) (.tail again) body)
          | .sumCases scrutinee first second =>
              (renameOption scrutinee drop).bind fun scrutinee =>
                (tailStepAt (PartialRenaming.lift drop) (.tail again) first).bind fun first =>
                  (tailStepAt (PartialRenaming.lift drop) (.tail again) second).map fun second =>
                    .sumCases scrutinee first second
          | _ => none)
termination_by structural _ _ _ _ _ phrase => phrase

/-- A tail child's step, at the partial renaming that erases `again` and at
`again` itself. -/
abbrev tailStep {current erased : Ctx} (drop : PartialRenaming current erased)
    (again : Var current (.arrow state (.thunk .sfin result))) {grade : Grade} {ty : Ty}
    (code : Code current grade ty) : Option (Code erased .sfin (.sum state ty)) :=
  tailStepAt drop again code

end Step

section Sound

/-- An again-free child steps as itself. -/
theorem tailStep_found {current erased : Ctx} {drop : PartialRenaming current erased}
    {again : Var current (.arrow state (.thunk .sfin result))} {grade : Grade} {ty : Ty}
    {code : Code current grade ty} {dropped : Code erased grade ty}
    (found : renameOption code drop = some dropped) :
    tailStep drop again code = finish dropped := by
  show tailStepAt drop again code = _
  unfold tailStepAt
  show ownOr drop code _ = _
  unfold ownOr
  rw [found]

/-- A forced thunk that names `again` steps when it is a call. -/
theorem tailStep_force {current erased : Ctx} {drop : PartialRenaming current erased}
    {again : Var current (.arrow state (.thunk .sfin result))} {grade : Grade} {ty : Ty}
    {thunk : Val current (.thunk grade ty)} (named : renameOption (Phrase.force thunk) drop = none) :
    tailStep drop again (Phrase.force thunk) = callThunk drop again thunk := by
  show tailStepAt drop again (Phrase.force thunk) = _
  rw [tailStepAt]
  simp only [ownAt, ownOr, named]

/-- A bind that names `again` steps in its continuation. -/
theorem tailStep_bind {current erased : Ctx} {drop : PartialRenaming current erased}
    {again : Var current (.arrow state (.thunk .sfin result))} {left right : Grade} {first ty : Ty}
    {source : Code current left first} {body : Code (first :: current) right ty}
    (named : renameOption (Phrase.bind source body) drop = none) :
    tailStep drop again (Phrase.bind source body) =
      joined left right (renameOption source drop)
        (tailStep (PartialRenaming.lift drop) (.tail again) body) := by
  show tailStepAt drop again (Phrase.bind source body) = _
  rw [tailStepAt]
  simp only [ownAt, ownOr, named]

/-- A case split that names `again` steps in its branches. -/
theorem tailStep_sumCases {current erased : Ctx} {drop : PartialRenaming current erased}
    {again : Var current (.arrow state (.thunk .sfin result))} {left right ty : Ty} {grade : Grade}
    {scrutinee : Val current (.sum left right)} {first : Code (left :: current) grade ty}
    {second : Code (right :: current) grade ty}
    (named : renameOption (Phrase.sumCases scrutinee first second) drop = none) :
    tailStep drop again (Phrase.sumCases scrutinee first second) =
      (renameOption scrutinee drop).bind fun scrutinee =>
        (tailStep (PartialRenaming.lift drop) (.tail again) first).bind fun first =>
          (tailStep (PartialRenaming.lift drop) (.tail again) second).map fun second =>
            .sumCases scrutinee first second := by
  show tailStepAt drop again (Phrase.sumCases scrutinee first second) = _
  rw [tailStepAt]
  simp only [ownAt, ownOr, named]

/-- A step at the child's own type, read at the `fix`'s result type. -/
def retype {erased : Ctx} {ty : Ty} (same : ty = result)
    (step : Code erased .sfin (.sum state ty)) : Code erased .sfin (.sum state result) :=
  same ▸ step

/-- A child at its own grade and type, read at the `fix` body's. -/
def recast {current : Ctx} {grade : Grade} {ty : Ty} (sameGrade : grade = .sfin)
    (sameTy : ty = result) (code : Code current grade ty) : Code current .sfin result :=
  sameGrade ▸ sameTy ▸ code

theorem none_of_omits {current : Ctx} {scope : Safe.FixScope state result context current}
    {judgment : Judgment} {phrase : Phrase current judgment} (named : scope.omits phrase = false) :
    renameOption phrase scope.drop = none := by
  unfold Safe.FixScope.omits at named
  cases found : renameOption phrase scope.drop with
  | none => rfl
  | some _ => rw [found] at named; cases named

/-- A readable child that strengthens past `again` strengthens to a phrase
safe everywhere. -/
theorem found_safe {current : Ctx} {scope : Safe.FixScope state result context current}
    {opened : Opened scope} {grade : Grade} {ty : Ty} {code : Code current grade ty}
    (readable : Readable opened code) {dropped : Code scope.erased grade ty}
    (found : renameOption code scope.drop = some dropped) : Safe dropped Measure.Set.univ := by
  cases readable with
  | own owned safe =>
      rw [owned] at found
      cases found
      exact safe
  | call _ _ =>
      rw [none_of_omits (scope.omits_call _)] at found
      cases found
  | bind named _ _ =>
      rw [none_of_omits named] at found
      cases found
  | cases named _ _ _ _ =>
      rw [none_of_omits named] at found
      cases found

/-- A call's step, bound into the loop's continuation, rewrites to the call. -/
theorem call_lawRefines {current : Ctx} (again : Var current (.arrow state (.thunk .sfin result)))
    (argument : Val current state) :
    LawRefines (Phrase.bind (Phrase.lift (Phrase.ret (Phrase.inl argument))) (tailAt again))
      (Phrase.force (Phrase.app (Phrase.var again) argument)) := by
  have lifted := Rewrite.lift_source_bind_lawRefines
    (Phrase.ret (Phrase.inl argument)) (tailAt again)
  have returned := Rewrite.ret_bind_lawRefines
    (LawRefines.refl (Phrase.inl argument : Val current (.sum state result))) (tailAt again)
  rw [tailAt_instantiate] at returned
  have selected := Rewrite.sumCases_inl_lawRefines argument
    (Phrase.force (Phrase.app (Phrase.var (Var.tail again)) (Phrase.var Var.head)))
    (Phrase.lift (Phrase.ret (Phrase.var (Var.head : Var (result :: current) result))))
  rw [call_instantiate] at selected
  exact lifted.trans (returned.trans selected)

/-- An again-free child's step, bound into the loop's continuation, rewrites to
the child. -/
theorem own_lawRefines {current : Ctx} (again : Var current (.arrow state (.thunk .sfin result)))
    {code : Code current .sfin result} (codeSafe : Safe code Measure.Set.univ) :
    LawRefines
      (Phrase.bind (Phrase.bind code (Phrase.ret (Phrase.inr (Phrase.var Var.head))))
        (tailAt again))
      code := by
  have associated := Rewrite.bind_assoc_sfin_lawRefines code
    ((Phrase.ret (Phrase.inr (Phrase.var (Var.head : Var (result :: current) result))) :
      Code (result :: current) .prob (.sum state result))) (tailAt again)
  rw [tailAt_rename] at associated
  have returned := Rewrite.ret_bind_lawRefines
    (LawRefines.refl (Phrase.inr (Phrase.var Var.head) : Val (result :: current) (.sum state result)))
    (tailAt (.tail again))
  rw [tailAt_instantiate] at returned
  have selected := Rewrite.sumCases_inr_lawRefines
    (Phrase.var (Var.head : Var (result :: current) result))
    (Phrase.force (Phrase.app (Phrase.var (Var.tail (Var.tail again))) (Phrase.var Var.head)))
    (Phrase.lift (Phrase.ret (Phrase.var (Var.head : Var (result :: result :: current) result))))
  rw [return_instantiate] at selected
  exact associated.trans ((Rewrite.bind_congr_lawRefines code (returned.trans selected)).trans
    (Rewrite.Global.bind_lift_return_lawRefines code codeSafe))

/-- A tail child's step is safe everywhere, and bound into the loop's
continuation it rewrites to the child. -/
@[trust_claim] theorem tailStep_sound {current : Ctx}
    {scope : Safe.FixScope state result context current} {opened : Opened scope} {grade : Grade}
    {ty : Ty} {code : Code current grade ty} (readable : Readable opened code) :
    ∀ (sameTy : ty = result) (sameGrade : grade = .sfin)
      {step : Code scope.erased .sfin (.sum state ty)},
      tailStep scope.drop scope.again code = some step →
        Safe step Measure.Set.univ ∧
          LawRefines
            (Phrase.bind (left := .sfin) (right := .sfin)
              ((retype sameTy step).rename opened.insert) (tailAt scope.again))
            (recast sameGrade sameTy code) := by
  induction readable with
  | @own current scope opened grade ty code dropped found safe =>
      intro sameTy sameGrade step stepped
      subst sameTy sameGrade
      rw [tailStep_found found] at stepped
      cases stepped
      have renamed := rename_of_renameOption code scope.drop opened.insert opened.insert_drop found
      subst renamed
      exact ⟨Safe.bind safe (Safe.ret (Safe.inr (Safe.var _))),
        own_lawRefines scope.again (Safe.rename dropped opened.insert safe)⟩
  | @call current scope opened argument dropped found safe =>
      intro sameTy sameGrade step stepped
      cases sameTy
      have called : callThunk scope.drop scope.again (Phrase.app (Phrase.var scope.again) argument) =
          (renameOption argument scope.drop).map fun dropped => .lift (.ret (.inl dropped)) := by
        simp [callThunk, callFunction, callOf]
      rw [tailStep_force (none_of_omits (scope.omits_call argument)), called, found,
        Option.map_some] at stepped
      cases stepped
      have renamed :=
        rename_of_renameOption argument scope.drop opened.insert opened.insert_drop found
      subst renamed
      exact ⟨Safe.lift (Safe.ret (Safe.inl safe)),
        call_lawRefines scope.again (dropped.rename opened.insert)⟩
  | @bind current scope opened left right first ty source body named sources _ _ bodyIH =>
      intro sameTy sameGrade step stepped
      subst sameTy
      rw [tailStep_bind (none_of_omits named)] at stepped
      cases foundSource : renameOption source scope.drop with
      | none =>
          rw [foundSource] at stepped
          cases left <;> cases right <;> cases stepped
      | some source' =>
          cases steppedBody :
              tailStep (PartialRenaming.lift scope.drop) (.tail scope.again) body with
          | none =>
              rw [foundSource, steppedBody] at stepped
              cases left <;> cases right <;> cases stepped
          | some body' =>
              rw [foundSource, steppedBody] at stepped
              have sourceSafe := found_safe sources foundSource
              have renamed :=
                rename_of_renameOption source scope.drop opened.insert opened.insert_drop
                  foundSource
              subst renamed
              cases right with
              | prob => cases left <;> cases stepped
              | sfin =>
                  obtain ⟨bodySafe, bodyRefines⟩ := bodyIH rfl rfl steppedBody
                  have bodyRefines : LawRefines
                      (Phrase.bind (body'.rename (opened.cons first).insert)
                        ((tailAt scope.again).rename (Renaming.lift (Renaming.weaken first))))
                      body := bodyRefines
                  cases left with
                  | prob =>
                      cases stepped
                      exact ⟨Safe.bind sourceSafe bodySafe,
                        (Rewrite.bind_assoc_lawRefines (source'.rename opened.insert)
                          (body'.rename (opened.cons first).insert) (tailAt scope.again)).trans
                          (Rewrite.bind_congr_lawRefines _ bodyRefines)⟩
                  | sfin =>
                      cases stepped
                      exact ⟨Safe.bind sourceSafe bodySafe,
                        (Rewrite.bind_assoc_sfin_lawRefines (source'.rename opened.insert)
                          (body'.rename (opened.cons first).insert) (tailAt scope.again)).trans
                          (Rewrite.bind_congr_lawRefines _ bodyRefines)⟩
  | @cases current scope opened left right ty grade scrutinee first second dropped named found
      safe _ _ firstIH secondIH =>
      intro sameTy sameGrade step stepped
      subst sameTy sameGrade
      rw [tailStep_sumCases (none_of_omits named), found, Option.bind_some] at stepped
      cases steppedFirst : tailStep (PartialRenaming.lift scope.drop) (.tail scope.again) first with
      | none => rw [steppedFirst] at stepped; cases stepped
      | some first' =>
          cases steppedSecond :
              tailStep (PartialRenaming.lift scope.drop) (.tail scope.again) second with
          | none => rw [steppedFirst, steppedSecond] at stepped; cases stepped
          | some second' =>
              rw [steppedFirst, steppedSecond] at stepped
              cases stepped
              obtain ⟨firstSafe, firstRefines⟩ := firstIH rfl rfl steppedFirst
              obtain ⟨secondSafe, secondRefines⟩ := secondIH rfl rfl steppedSecond
              have renamed :=
                rename_of_renameOption scrutinee scope.drop opened.insert opened.insert_drop found
              subst renamed
              exact ⟨Fold.Laws.sumCases_safe_everywhere safe firstSafe secondSafe,
                (Rewrite.bind_sumCases_lawRefines _ _ _ _).trans
                  (Rewrite.sumCases_congr_lawRefines _ firstRefines secondRefines)⟩

/-- The body's own scope erases `again` back to the state loop's step
context. -/
theorem root_insert :
    @Eq (Renaming (state :: context) (state :: Code.stateAgain state result :: context))
      (Opened.root (state := state) (result := result) (context := context)).insert
      (Renaming.lift (Renaming.weaken _)) := by
  funext ty boundVar
  cases boundVar <;> rfl

/-- The state loop's body reads: its step never names `again`, and its
continuation is a case split of a call and a return. -/
theorem stateBody_readable {step : Code (state :: context) .sfin (.sum state result)}
    (stepSafe : Safe step Measure.Set.univ) :
    Readable (Opened.root (state := state) (result := result) (context := context))
      (Phrase.bind (Code.stateSource step) (Code.stateTail context state result)) := by
  have found : renameOption (Code.stateSource step)
      (Safe.FixScope.root state result context).drop = some step := by
    rw [Code.stateSource, PartialRenaming.renameOption_rename step _ _ (fun boundVar => some boundVar)
      (fun boundVar => by cases boundVar <;> rfl)]
    exact PartialRenaming.renameOption_identity step
  have named : (Safe.FixScope.root state result context).omits
      (Phrase.bind (Code.stateSource step) (Code.stateTail context state result)) = false := by
    have tailNamed : renameOption (Code.stateTail context state result)
        (PartialRenaming.lift (Safe.FixScope.root state result context).drop) = none :=
      rfl
    show (Phrase.bind <$> renameOption (Code.stateSource step) _ <*>
      renameOption (Code.stateTail context state result) _).isSome = false
    rw [found, tailNamed]
    rfl
  exact .bind named (.own found stepSafe)
    (.cases rfl rfl (Safe.var _) (.call rfl (Safe.var _)) (.own rfl (Safe.lift (Safe.ret (Safe.var _)))))

/-- A tail body's step, run as a state loop, rewrites to the `fix`. -/
@[trust_claim] theorem stateFix_lawRefines (init : Val context state)
    {body : Code (state :: Code.stateAgain state result :: context) .sfin result}
    (readable : Readable Opened.root body) {step : Code (state :: context) .sfin (.sum state result)}
    (stepped : tailStep (Safe.FixScope.root state result context).drop (.tail .head) body =
      some step) :
    LawRefines (Code.stateFix init step) (Phrase.fix init body) := by
  obtain ⟨stepSafe, refines⟩ := tailStep_sound readable rfl rfl stepped
  rw [root_insert] at refines
  exact Congr.fix_congr_lawRefines (stateBody_readable stepSafe) readable refines

/-- A tail body's step, run as a promoted state loop, rewrites to the promoted
`fix`. -/
@[trust_claim] theorem stateLoop_lawRefines (init : Val context state)
    {body : Code (state :: Code.stateAgain state result :: context) .sfin result}
    (readable : Readable Opened.root body) {step : Code (state :: context) .sfin (.sum state result)}
    (stepped : tailStep (Safe.FixScope.root state result context).drop (.tail .head) body =
      some step) :
    LawRefines (Code.stateLoop init step) (Code.promote (Phrase.fix init body)) :=
  Rewrite.promote_congr_lawRefines (stateFix_lawRefines init readable stepped)

end Sound

end RePPL.Ch.Meaning.Fix.Tail
